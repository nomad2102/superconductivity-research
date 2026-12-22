"""Independent density-field samples for the dimer, ordinary and joint targets."""

import csv
import math
import os

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np

from hopping import DIMER, HERE, settings


SAMPLES = 10_000
SEED = 271828

# One-spin states have masks 0, 1, 2, 3. A product state has index 4*up + down.
ANN = np.zeros((2, 4, 4))
ANN[0, 0, 1] = ANN[0, 2, 3] = 1
ANN[1, 0, 2] = 1
ANN[1, 1, 3] = -1
PAIR_ABS = sum(np.kron(abs(c), abs(c)) for c in ANN) / math.sqrt(2)


def single_kernel(nu, step):
    y = math.exp(step * nu)
    c, s = y * math.cosh(step), y * math.sinh(step)
    return np.array([[1, 0, 0, 0], [0, c, s, 0], [0, s, c, 0], [0, 0, 0, y*y]])


def insertions(a, b):
    """Scaled a^2, pair numerator and its positive proposal counterpart.

    The inputs are two batches of half-products. Each is normalized by
    any common positive scalar. All three outputs share the same scale.
    """
    def trace(x, y):
        return np.einsum("ijk,ikj->i", x, y)

    def pair(operators):
        return sum(trace(b @ i, a @ j.T)**2 for i in operators for j in operators) / 2

    return trace(b, a)**2, pair(ANN), pair(abs(ANN))


def endpoints(half, joint):
    """Return all possible boundary labels with their cumulative probabilities.

    The high path goes from l to k. The low path goes from p to q.
    """
    weights = np.einsum("qp,kl,pk,ql->pqkl", half, half, np.eye(16), np.eye(16))
    if joint:
        weights += np.einsum("qp,kl,pk,ql->pqkl", half, half, PAIR_ABS, PAIR_ABS)
    indices = np.nonzero(weights)
    cdf = np.cumsum(weights[indices])
    return np.array(indices), cdf / cdf[-1]


class Dimer:
    def __init__(self, g, nu, step=.05, h=100):
        self.h = h
        k = single_kernel(nu, step)
        occ = np.array([[0, 0], [1, 0], [0, 1], [1, 1]])
        total = (occ[:, None, :] + occ[None, :, :]).reshape(16, 2)
        singles = (total == 1).sum(axis=1)
        self.transfer = np.kron(k, k) * np.exp(-step * g * singles / 2)
        lam = math.acosh(math.exp(step * g / 2))
        self.plus = (1 + np.tanh(lam * (total - 1))) / 2
        self.slices = k[None, :, :] * np.exp(lam * (2*occ-1) @ occ.T)[:, None, :]
        # Given a current state and the final state, sample the next state
        # proportional to T[next,current] (T^remaining)[final,next].
        self.cdf = np.empty((h, 16, 16, 16))
        power = np.eye(16)
        for remaining in range(h):
            raw = np.cumsum(self.transfer.T[:, None, :] * power[None, :, :], axis=2)
            self.cdf[remaining] = raw / np.where(raw[:, :, -1:] > 0, raw[:, :, -1:], 1)
            power = power @ self.transfer
        self.half = power

    def paths(self, rng, start, finish):
        current = start
        n = len(start)
        r = np.broadcast_to(np.eye(4), (n, 4, 4))
        for remaining in range(self.h - 1, -1, -1):
            # KD means the field is drawn at the pre-hop state.
            signs = rng.random((n, 2)) < self.plus[current]
            field = signs[:, 0].astype(int) + 2 * signs[:, 1]
            r = self.slices[field] @ r
            u = rng.random((n, 1))
            current = (self.cdf[remaining, current, finish] <= u).sum(axis=1)
        if not np.array_equal(current, finish):
            raise ArithmeticError("Path missed its chosen endpoint")
        return r / r.max(axis=(1, 2), keepdims=True)

    def draw(self, seed, samples, joint):
        rng = np.random.Generator(np.random.PCG64(seed))
        labels, cdf = endpoints(self.half, joint)
        values = []
        proposals = 0
        while len(values) < samples:
            n = min(samples - len(values), 1024)
            p, q, k, l = labels[:, np.searchsorted(cdf, rng.random(n), side="right")]
            a, b = self.paths(rng, l, k), self.paths(rng, p, q)
            z, x, xhat = insertions(a, b)
            if np.any(z <= 0) or np.any(x > xhat * (1 + 1e-12)):
                raise ArithmeticError("Dimer trace or majorant failure")
            if joint:
                accept = rng.random(n) < (z + x) / (z + xhat)
                values.extend((x / (z + x))[accept])
            else:
                values.extend(x / z)
            proposals += n
        return np.array(values), proposals


def interval(mean, samples, family=4, alpha=.05):
    """Inverse transform of a two-sided Hoeffding interval with Bonferroni."""
    error = math.sqrt(math.log(2 * family / alpha) / (2 * samples))
    lo = max(0., mean - error)
    hi = min(1., mean + error)
    return lo / (1 - lo), hi / (1 - hi) if hi < 1 else math.inf


def rows(samples=SAMPLES):
    for index, (g, nu, setting) in enumerate(settings(DIMER)):
        model = Dimer(g, float(nu))
        first_seed = SEED + 2 * index
        direct, count = model.draw(first_seed, samples, joint=False)
        bounded, proposals = model.draw(first_seed + 1, samples, joint=True)
        mean = float(bounded.mean())
        lo, hi = interval(mean, samples)
        yield dict(setting=setting, U=-g, nu=f"{float(nu):.6f}",
                   direct_seed=first_seed, direct_draws=count,
                   direct_mean=float(direct.mean()), direct_max=float(direct.max()),
                   direct_median=float(np.median(direct)), joint_seed=first_seed+1,
                   joint_proposals=proposals, joint_rejections=proposals-samples,
                   joint_draws=samples, joint_bounded_mean=mean,
                   joint_estimate=mean/(1-mean), joint_lower=lo, joint_upper=hi)


if __name__ == "__main__":
    records = list(rows())
    with (HERE / "samples.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, list(records[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)
    for row in records:
        print(row["setting"], row["U"], row["direct_mean"], row["joint_estimate"],
              row["joint_lower"], row["joint_upper"], row["joint_rejections"])
