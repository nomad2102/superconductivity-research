"""Paper 5. Finite two-band experiment at 300 K. No network or external solver."""
import argparse
import csv
import hashlib
import importlib.util
import itertools
import math
import os
from pathlib import Path

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "mgb2-two-gap"
INPUTS = {
    "model.py": "7751725090f172e9083c731f96029dc635cb8cc4ce49f6b0b8def0b845fa9a03",
    "spectra.csv": "b895391904b539006ff6e42c0e9f00386822478e3431a339a5b25cde7537410a",
    "alternate.csv": "583168abee3ef39fdb6b4c2dbd9c8b715c6bedd01687ad6e8c1bdb9a96b26a8c",
}
KT = 300 * 0.08617333262145  # meV
R = 155 / 213  # N_sigma / N_pi
CROSS = 0.213
BAND = np.array([[1., -np.sqrt(R)], [-np.sqrt(R), R]])
TOL = 1e-10


def source():
    for name, expected in INPUTS.items():
        data = (SOURCE / name).read_bytes().replace(b"\r\n", b"\n")
        # The archive can be checked out with either line ending.
        if expected not in (hashlib.sha256(data).hexdigest(),
                             hashlib.sha256(data.replace(b"\n", b"\r\n")).hexdigest()):
            raise ValueError(f"Unexpected input {name}")
    spec = importlib.util.spec_from_file_location("two_gap", SOURCE / "model.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def close(a, b):
    np.testing.assert_allclose(a, b, atol=TOL, rtol=0)


def vertices(cap, total):
    """Vertices have at most one fractional bin. Emit a corner only once."""
    active = np.flatnonzero(cap > 0)
    if not 0 <= total <= sum(cap) + 1e-14:
        raise ValueError("Infeasible interband total")
    if not active.size:
        yield np.zeros_like(cap)
        return
    for pivot in active:
        rest = active[active != pivot]
        for bits in itertools.product((0, 1), repeat=len(rest)):
            w = np.zeros_like(cap)
            w[rest] = cap[rest] * bits
            gap = total - w.sum()
            if -1e-14 <= gap <= cap[pivot] + 1e-14:
                corner = min(abs(gap), abs(gap-cap[pivot])) <= 1e-14
                if corner and pivot != active[0]:
                    continue
                w[pivot] = np.clip(gap, 0, cap[pivot])
                yield w


def allocate(cost, cap, total):
    order = np.argsort(cost)
    available = cap[order]
    w = np.zeros_like(cap)
    w[order] = np.clip(total - np.r_[0., np.cumsum(available)[:-1]], 0, available)
    close(w.sum(), total)
    return w


def transfers(energy, n):
    return 1 / (1 + (2 * np.pi * KT * np.arange(2*n) / energy[:, None])**2)


def fold(c):
    """Fold positive and negative fermionic frequencies. c includes transfer zero."""
    k = np.arange(len(c)//2)
    p = 2*k+1
    return (c[abs(k[:, None]-k)] + c[k[:, None]+k+1]) / np.sqrt(p[:, None]*p)


def mass(c):
    p = 2*np.arange(len(c)//2)+1
    return np.diag((2*np.cumsum(c[:len(p)])-c[0])/p)


def single(c):
    return fold(c) - mass(c)


def direct(four):
    ss, sp, ps, pp = four
    close(ps, R*sp)
    return np.block([[fold(ss)-mass(ss+sp), np.sqrt(R)*fold(sp)],
                     [fold(ps)/np.sqrt(R), fold(pp)-mass(ps+pp)]])


def top(a):
    return np.linalg.eigvalsh(a)[-1]


def pair_bound(ss, sp, pp):
    # Norms avoid assuming equality of the spectral norm and algebraic top.
    a, b, d = (np.max(abs(np.linalg.eigvalsh(single(v)))) for v in (ss, sp, pp))
    return 0.5*(a+d+np.hypot(a-d, 2*np.sqrt(R)*b))


def cuts(z):
    """All pairwise symbol crossings on the unit interval."""
    out = [0., 1.]
    for a, b in itertools.combinations(z, 2):
        if a == b:
            continue
        a, b = sorted((a, b))
        fa, fb = a/math.sinh(a), b/math.sinh(b)
        low, high = 0., 1.
        for _ in range(55):
            mid = (low+high)/2
            if fa*math.cosh(a*mid) > fb*math.cosh(b*mid):
                low = mid
            else:
                high = mid
        out.append((low+high)/2)
    return sorted(set(out))


def primitive(z, s, n):
    """Integral from 0 to s of each symbol times cos(pi k(1-t))."""
    z = z[:, None]
    k = np.arange(2*n)
    q = np.pi*k
    numer = z*np.sinh(z*s)*np.cos(q*s) + q*np.cosh(z*s)*np.sin(q*s)
    return (-1.)**k * z/np.sinh(z) * numer/(z*z+q*q)


def floors(energy, cap, total, n):
    z = energy/(2*KT)
    h = z/np.sinh(z)
    scalar = np.zeros(2*n)
    scalar[0] = allocate(h, cap, total) @ h
    envelope = np.zeros(2*n)
    points = cuts(z)
    for left, right in zip(points, points[1:]):
        cost = h*np.cosh(z*(left+right)/2)
        w = allocate(cost, cap, total)
        envelope += w @ (primitive(z, right, n)-primitive(z, left, n))
    return fold(scalar), fold(envelope)


def binned(channels, width):
    size = 1 + int(max(e.max() for e, _ in channels)//width)
    w = np.array([np.bincount((e//width).astype(int), weights=a, minlength=size)
                  for e, a in channels])
    close(w.sum(axis=1), [1.017, CROSS, 0.155, 0.448])
    close(w[2], R*w[1])
    return width*(np.arange(size)+.5), w


def run(label, channels, width, n):
    energy, w = binned(channels, width)
    rows = np.array([w[0]+w[1], w[2]+w[3]])
    cap = np.minimum(rows[0], rows[1]/R)
    c = transfers(energy, n)
    close(primitive(energy/(2*KT), 1., n), c)
    a, b = rows @ c
    unpenalized = np.kron(np.diag([1., 0.]), single(a)) + np.kron(np.diag([0., 1.]), single(b))
    constant, envelope = floors(energy, cap, CROSS, n)

    def score(penalty):
        return top(unpenalized - np.kron(BAND, penalty))

    raw = top(direct([v @ transfers(e, n) for e, v in channels]))
    known = top(direct(w @ c))
    close(unpenalized - np.kron(BAND, fold(w[1] @ c)), direct(w @ c))
    d, s, u = top(unpenalized), score(constant), score(envelope)
    v, pair, slack, best = -np.inf, -np.inf, np.inf, None
    count = 0
    for x in vertices(cap, CROSS):
        count += 1
        if abs(x.sum()-CROSS) > TOL or min(x) < -TOL or max(x-cap) > TOL:
            raise ArithmeticError("Invalid vertex")
        y = x @ c
        p = fold(y)
        slack = min(slack, np.linalg.eigvalsh(p-envelope)[0])
        val = score(p)
        pair = max(pair, pair_bound(a-y, y, b-R*y))
        if val > v:
            v, best = val, x
    if not (known <= v+TOL and v <= u+TOL and u <= s+TOL and s <= d+TOL
            and v <= pair+TOL and slack >= -TOL and known > 0):
        raise ArithmeticError("Comparison or positivity check failed")
    y = best @ c
    close(top(direct([a-y, y, R*y, b-R*y])), v)
    keys = dict(source=label, bin_meV=width, positive_frequencies=n)
    scores = dict(**keys, vertices=count, unbinned=raw, original=known, V=v, D=d, S=s,
                  U=u, B=pair, scale_V=1/v, scale_D=1/d, scale_S=1/s, scale_U=1/u,
                  scale_B=1/pair, excess=u/v-1, reduction=1-u/d, min_slack=slack,
                  meets_targets=int(u/v <= 1.05 and u/d <= 0.90))
    allocations = [dict(**keys, energy_meV=e, sigma_row=rs, pi_row=rp, cap=m,
                        original_sp=x, maximizing_sp=t)
                   for e, rs, rp, m, x, t in zip(energy, *rows, cap, w[1], best)]
    return scores, allocations


def save_or_check(name, data, write):
    path = ROOT / name
    if write:
        with path.open("w", newline="", encoding="ascii") as f:
            table = csv.DictWriter(f, fieldnames=list(data[0]))
            table.writeheader()
            table.writerows(data)
    else:
        with path.open(encoding="ascii") as f:
            saved = list(csv.DictReader(f))
        for item, record in zip(data, saved, strict=True):
            if item.keys() != record.keys() or item["source"] != record["source"]:
                raise ValueError("Results or labels changed")
            close([v for k, v in item.items() if k != "source"],
                  [float(record[k]) for k in item if k != "source"])


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true", help="regenerate both CSV files")
    args = p.parse_args()
    mod = source()
    results, allocations = [], []
    for label, kind in [("Golubov", "normalized"), ("Mitrovic", "alternate")]:
        data = mod.channels(kind)
        for width, n in [(15, 16), (15, 32), (10, 16)]:
            row, bins = run(label, data, width, n)
            print(row)
            results.append(row)
            allocations.extend(bins)
    save_or_check("scores.csv", results, args.write)
    save_or_check("allocations.csv", allocations, args.write)
    print("Saved both CSV files." if args.write else "Both CSV files reproduced.")


if __name__ == "__main__":
    main()
