"""Clean two-band imaginary-axis Eliashberg model in meV and kelvin."""
from pathlib import Path
import csv
import numpy as np

ROOT = Path(__file__).resolve().parent
KB = 0.08617333262145
HC = 0.1239841984332  # meV per inverse cm
LAM = np.array([[1.017, .213], [.155, .448]])
MU = np.array([[.210, .095], [.069, .172]])
OMEGA_C = 750.
CHANNELS = ("ss", "sp", "ps", "pp")


def spectra(alternate=False):
    with (ROOT / ("alternate.csv" if alternate else "spectra.csv")).open() as stream:
        rows = list(csv.reader(stream))[1:]
    result = {}
    for name in CHANNELS:
        values = [[float(x)*(1 if alternate else HC), float(y)] for key, x, y in rows if key == name]
        energy, density = np.asarray(values).T
        assert energy[0] == density[0] == 0 and np.all(np.diff(energy) > 0)
        widths = np.gradient(energy)
        widths[-1] /= 2
        weights = 2 * widths[1:] * density[1:].clip(0) / energy[1:]
        mask = weights > 0
        result[name] = (energy[1:][mask], weights[mask])
    return result


def channels(kind="normalized"):
    """Quadrature weights sum to lambda in each channel, except for the raw control."""
    original = spectra(kind == "alternate")
    result = []
    for i, name in enumerate(CHANNELS):
        e, w = original[name]
        if kind == "einstein":
            e, w = np.array([66.4 if i == 0 else 62.]), np.ones(1)
        elif kind in ("normalized", "alternate") and name in ("sp", "ps"):
            # Enforce equal normalized interband shapes as required by reciprocity.
            a, b = original["sp"], original["ps"]
            e = np.r_[a[0], b[0]]
            w = np.r_[a[1]/a[1].sum(), b[1]/b[1].sum()]
        elif kind not in ("normalized", "raw", "separate", "alternate"):
            raise ValueError(kind)
        result.append((e, w if kind == "raw" else w * LAM.flat[i] / w.sum()))
    return result


def kernel(q, data):
    out = np.empty((len(q), 4))
    for i, (e, w) in enumerate(data):
        for k in range(0, len(q), 512):
            grid = q[k:k+512, None]
            out[k:k+512, i] = (1/(1+(grid/e)**2)) @ w
    return out.reshape(-1, 2, 2)


class Problem:
    def __init__(self, T, data, cutoff=3000., mu_scale=1., only=None):
        self.h = np.pi * KB * T
        # Small prime factors keep the FFT fast and still cover the requested tail.
        n0 = max(8, int(np.ceil(cutoff / (2*self.h))))
        n = n0
        while True:
            k = n
            for p in (2, 3, 5, 7):
                while k % p == 0:
                    k //= p
            if k == 1:
                break
            n += 1
        self.n = n
        self.w = self.h * (1 + 2*np.arange(n))[:, None]
        self.m = int(np.sum(self.w < OMEGA_C))
        self.mu = mu_scale * MU
        self.L = kernel(2*self.h*np.arange(2*n), data)
        if only is not None:
            mask = np.zeros((2, 2))
            mask[only, only] = 1
            self.L *= mask
            self.mu *= mask
        self.anchor = 0 if only is None else only
        self.fft = np.fft.rfft(np.concatenate([self.L, self.L[:1]*0,
                                               self.L[:0:-1]]), axis=0).real

    def conv(self, x, sign):
        """Mirror fermionic inputs, zero pad and convolve in the Matsubara index."""
        n = self.n
        z = np.fft.rfft(np.concatenate([sign*x[::-1], x]), n=4*n, axis=0)
        y = np.einsum("fij,fj->fi", self.fft, z)
        return np.fft.irfft(y, n=4*n, axis=0)[n:2*n]

    def Z(self, r):
        return 1 + self.h * self.conv(self.w/r, -1) / self.w

    def pairing(self, g):
        return self.h * (self.conv(g, 1) - 2 * self.mu @ g[:self.m].sum(axis=0))

    def step(self, gap):
        r = np.hypot(self.w, gap)
        return self.pairing(gap/r) / self.Z(r)

    def leading(self):
        """Power iteration on the normal-state derivative, with residual check."""
        z = self.Z(np.ones((self.n, 2))*self.w)
        x = np.ones_like(z)
        for _ in range(200):
            v = self.pairing(x/self.w)/z
            eig = v[0, self.anchor]
            if np.max(abs(v - eig*x)) < 1e-11:
                if eig <= 0:
                    raise ArithmeticError("Nonpositive leading eigenvalue")
                return eig, x
            x = v/eig
        raise ArithmeticError("No linear convergence")

    def solve(self, seed=(8., 3.)):
        """Type II Anderson mixing with a short residual history."""
        d = np.broadcast_to(seed, (self.n, 2)).copy()
        history = []
        for it in range(1, 201):
            f = self.step(d)
            r = f - d
            err = np.max(abs(r))
            if err < 1.e-10:
                if np.min(d[0]) <= 1.e-5:
                    raise ArithmeticError("No positive two-band branch")
                return d, it, err
            history = (history + [(f, r)])[-5:]
            d = f
            if it >= 5:
                dr = np.array([(q - r).ravel() for _, q in history[:-1]])
                c = np.linalg.lstsq(dr.T, -r.ravel(), rcond=1.e-11)[0]
                proposal = f + sum(a*(g - f) for a, (g, _) in zip(c, history[:-1]))
                if np.all(proposal[0] > 0.) and np.max(abs(proposal)) < 30.:
                    d = proposal
        raise ArithmeticError("No nonlinear convergence")


def transition(data, bounds=(22., 60.), **kwargs):
    lo, hi = bounds
    def evaluate(t):
        return Problem(t, data, **kwargs).leading()[0]
    assert evaluate(lo) > 1 > evaluate(hi)
    while hi-lo > .001:
        mid = (lo + hi) / 2
        if evaluate(mid) > 1:
            lo = mid
        else:
            hi = mid
    return lo, hi


def proxy(w, gap, order=2, count=5):
    """Local even polynomial extrapolation. This is NOT a retarded solution."""
    values = []
    x = -(w[:count, 0]/10)**2
    for d in gap.T:
        p = np.polynomial.Polynomial.fit(x, d[:count], order)
        z = d[0]
        for _ in range(20):
            z = p((z/10)**2)
        if not 0 < z < 15 or abs(p((z/10)**2)-z) > 1.e-8:
            raise ArithmeticError("Failed local extrapolation")
        values.append(z)
    return np.array(values)
