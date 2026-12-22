"""Independent path proposals and density fields for open nearest-neighbor chains."""

import csv
import math
import os
from itertools import product

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np

from certify import HERE, CASES, hp

SAMPLES = 10000
BATCH = 256
SEED = 314159


def kernels(a, nu, step):
    """Positive Taylor series for the one-spin kinetic exponential."""
    result = []
    for u in range(a+1):
        masks = hp.states(a, u)
        hop = np.zeros((len(masks), len(masks)))
        for i, m in enumerate(masks):
            for j in range(a-1):
                if (m >> j) & 3 in (1, 2):
                    hop[i, masks.index(m ^ (3 << j))] = step
        if hop.sum(axis=1).max() > 1:
            raise ValueError("Reduce step")
        k = np.eye(len(masks))
        for j in range(28, 0, -1):
            k = np.eye(len(masks))+hop@k/j
        result.append(k*math.exp(step*nu*u))
    return result


class Chain:
    def __init__(self, a, g, nu, step=.05, h=100):
        self.a, self.h = a, h
        r = np.arange(a)
        occ = ((np.arange(2**a)[:, None] >> r) & 1)
        k = kernels(a, nu, step)
        lam = math.acosh(math.exp(step*g/2))
        # Occupation states are grouped by their two particle counts.
        # Store outward and inward rows compactly with zero right padding.
        width = math.comb(a, a//2)**2
        self.first = np.empty(4**a, dtype=np.int32)
        self.plus = np.empty((4**a, a))
        self.sections = {}
        self.powers = {}
        lengths = {h}
        while True:
            more = {i for n in lengths if n > 1 for i in (n//2, n-n//2)}
            if more <= lengths:
                break
            lengths.update(more)
        for n in sorted(lengths):
            self.powers[n] = np.zeros((2, 4**a, width))
        start = 0
        for u, v in product(range(a+1), repeat=2):
            masks = list(product(hp.states(a, u), hp.states(a, v)))
            idx = np.array(masks)
            total = occ[idx].sum(axis=1)
            size = len(masks)
            rows = self.sections[u, v] = slice(start, start+size)
            self.first[rows] = start
            self.plus[rows] = (1+np.tanh(lam*(total-1)))/2
            step_uv = np.kron(k[u], k[v])*np.exp(-step*g*(total == 1).sum(axis=1)/2)
            for n, power in self.powers.items():
                mat = np.linalg.matrix_power(step_uv, n)
                power[0, rows, :size] = mat
                power[1, rows, :size] = mat.T
            start += size
        self.slices = []
        for u in range(a+1):
            field = np.exp(lam*(2*occ-1)@occ[hp.states(a, u)].T)
            self.slices.append(k[u][None]*field[:, None, :])
        self.links = []
        for site in range(a):
            group = []
            for u in range(1, a+1):
                low, high = hp.states(a, u-1), hp.states(a, u)
                entries = [(low.index(mask ^ (1 << site)), j, hp.phase(mask, site))
                           for j, mask in enumerate(high) if mask & (1 << site)]
                group.append(np.asarray(entries).T)
            self.links.append(group)

    def boundary_terms(self, joint):
        """Generate identity and absolute pair labels for both halves."""
        half = self.powers[self.h][0]
        for (u, v), rows in self.sections.items():
            diag = np.arange(rows.start, rows.stop, dtype=np.int32)
            choices = [(diag, diag, 1.)]
            if joint and u and v:
                p, k, _ = np.array(list(hp.links(self.a, u, v, "abs_pair")),
                                   dtype=np.int32).T
                choices.append((p+self.sections[u-1, v-1].start, k+rows.start,
                                1/self.a))
            for kind, (low, high, weight) in enumerate(choices):
                p, q = np.repeat(low, len(low)), np.tile(low, len(low))
                k, l = np.repeat(high, len(high)), np.tile(high, len(high))
                mass = weight*half[q, p-self.first[p]]*half[k, l-self.first[l]]
                yield np.stack((l, k, p, q)), mass, kind

    def balance(self):
        """Return 1/P_hat directly from the two unsigned boundary sums."""
        totals = np.zeros(2)
        for _, mass, kind in self.boundary_terms(True):
            totals[kind] += mass.sum()
        return totals[0]/totals[1]

    def endpoints(self, joint, pair_scale=1.):
        """Normalize the boundary proposal with an optional pair multiplier."""
        masses, labels = [], []
        for label, mass, kind in self.boundary_terms(joint):
            labels.append(label)
            masses.append(pair_scale*mass if kind else mass)
        cdf = np.cumsum(np.concatenate(masses))
        return np.concatenate(labels, axis=1), cdf/cdf[-1], cdf[-1]

    def bridge(self, rng, initial, final):
        """Subdivide the time interval, drawing conditional midpoints recursively."""
        states = np.empty((self.h+1, len(initial)), dtype=np.int32)
        states[0], states[-1] = initial, final
        first = self.first[initial]
        if np.any(first != self.first[final]):
            raise ValueError("Bridge cannot change the particle numbers")
        stack = [(0, self.h)] if self.h > 1 else []
        while stack:
            i, j = stack.pop()
            m = (i+j)//2
            left = self.powers[m-i][1, states[i]]
            right = self.powers[j-m][0, states[j]]
            cdf = np.cumsum(left*right, axis=1)
            u = rng.random((len(initial), 1))*cdf[:, -1:]
            states[m] = first+(cdf <= u).sum(axis=1)
            if m-i > 1:
                stack.append((i, m))
            if j-m > 1:
                stack.append((m, j))
        if np.any(self.first[states] != first):
            raise ArithmeticError("Invalid bridge state")
        signs = rng.random((self.h, len(initial), self.a)) < self.plus[states[:-1]]
        return signs@(1 << np.arange(self.a))

    def propagate(self, fields):
        """Compute all one-spin number sectors, retaining their relative scales."""
        blocks = []
        for table in self.slices:
            x = table[fields[0]]
            for field in fields[1:]:
                x = table[field]@x
            blocks.append(x)
        return blocks

    def insertions(self, first, second):
        """Evaluate a², M and M_hat by contracting the two sets of half-products."""
        z = sum(np.einsum("bij,bji->b", x, y) for x, y in zip(first, second))
        pair, major = np.zeros_like(z), np.zeros_like(z)
        for i, j in product(self.links, repeat=2):
            signed, absolute = np.zeros_like(z), np.zeros_like(z)
            for x, y, (p, k, s), (q, l, t) in zip(first[1:], second[:-1], i, j):
                terms = x[:, k[:, None], l]*y[:, q, p[:, None]]
                signed += np.einsum("bij,i,j->b", terms, s, t)
                absolute += terms.sum(axis=(1, 2))
            pair += signed**2
            major += absolute**2
        return z**2, pair/self.a, major/self.a

    def scaled_insertions(self, fields):
        """Scale each half-product uniformly across all number sectors."""
        blocks = self.propagate(fields)
        n = fields.shape[1]//2
        maximum = np.maximum.reduce([x.max(axis=(1, 2)) for x in blocks])
        for x in blocks:
            # Opposite signs throughout the two halves can make the pair
            # square subnormal if each half is scaled to one. A power of
            # two preserves the significand and leaves headroom at both ends.
            x /= maximum[:, None, None]
            np.ldexp(x, 100, out=x)
        return self.insertions([x[:n] for x in blocks], [x[n:] for x in blocks])

    def draw(self, seed, count, joint, pair_scale=1.):
        if not math.isfinite(pair_scale) or pair_scale <= 0:
            raise ValueError("Pair scale must be finite and positive")
        rng = np.random.Generator(np.random.PCG64(seed))
        labels, cdf, _ = self.endpoints(joint, pair_scale)
        values = []
        attempts = 0
        while len(values) < count:
            n = min(BATCH, count-len(values))
            l, k, p, q = labels[:, np.searchsorted(cdf, rng.random(n), side="right")]
            fields = self.bridge(rng, np.r_[l, p], np.r_[k, q])
            z, pair, major = self.scaled_insertions(fields)
            if not (np.all(np.isfinite(z+major)) and np.all(z > 0)
                    and np.all(pair > 0)
                    and np.all(pair <= major*(1+1e-12))):
                raise ArithmeticError("Invalid trace or pair majorant")
            if joint:
                pair *= pair_scale
                major *= pair_scale
                keep = rng.random(n) < (z+pair)/(z+major)
                values.extend((pair/(z+pair))[keep])
            else:
                values.extend(pair/z)
            attempts += n
        return np.array(values), attempts


def interval(mean, n, family=len(CASES)):
    eps = math.sqrt(math.log(2*family/.05)/(2*n))
    a, b = max(0, mean-eps), mean+eps
    return a/(1-a), b/(1-b) if b < 1 else math.inf


def run(row, index, count=SAMPLES):
    model = Chain(int(row["sites"]), -int(row["U"]), float(row["nu"]))
    seed = SEED+2*index
    direct, _ = model.draw(seed, count, False)
    bounded, proposed = model.draw(seed+1, count, True)
    mean = bounded.mean()
    low, high = interval(mean, count)
    return dict(sites=model.a, U=row["U"], nu=row["nu"], draws=count,
                direct_seed=seed, direct_mean=direct.mean(), direct_max=direct.max(),
                direct_median=np.median(direct), joint_seed=seed+1,
                joint_proposals=proposed, joint_rejections=proposed-count,
                bounded_mean=mean, joint_estimate=mean/(1-mean),
                joint_lower=low, joint_upper=high)


if __name__ == "__main__":
    with (HERE/"certificates.csv").open(newline="", encoding="utf-8") as file:
        rows = list(csv.DictReader(file))
    assert [(int(r["sites"]), -int(r["U"])) for r in rows] == list(CASES)
    with (HERE/"samples.csv").open("w", newline="", encoding="utf-8") as file:
        for i, row in enumerate(rows):
            result = run(row, i)
            if not i:
                writer = csv.DictWriter(file, list(result), lineterminator="\n")
                writer.writeheader()
            writer.writerow(result)
            file.flush()
            print(result, flush=True)
