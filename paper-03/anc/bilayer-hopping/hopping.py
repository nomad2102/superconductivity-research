"""Certified midpoint and sampling bounds on small hopping graphs.

Run with Python 3.12. Standard library only. Energies are in hopping units.
"""

import csv
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
SCALE = 10**64
DEGREE = 56
assert 2 * SCALE < factorial(DEGREE + 1)


def exp_floor(matrix, denominator):
    """Center in units of 1/SCALE with entrywise absolute error <= 2.

    Compute the Taylor polynomial exactly using backwards Horner evaluation.
    The infinity norm of its argument is <= 1. Hence the first omitted
    term times two bounds the tail by < 1/SCALE, before flooring.
    """
    if denominator <= 0 or max(sum(map(abs, row)) for row in matrix) > denominator:
        raise ValueError("Exponential argument must have infinity norm at most one")
    n = len(matrix)
    result = [[int(i == j) for j in range(n)] for i in range(n)]
    den = 1
    for k in range(DEGREE, 0, -1):
        den *= k * denominator
        cols = list(zip(*result))
        result = [[sum(a * b for a, b in zip(row, col)) + den * (i == j)
                   for j, col in enumerate(cols)] for i, row in enumerate(matrix)]
    return [[v * SCALE // den for v in row] for row in result]


@lru_cache(None)
def states(sites, number):
    return [mask for mask in range(1 << sites) if mask.bit_count() == number]


def phase(mask, site):
    return (-1)**((mask & ((1 << site) - 1)).bit_count())


@dataclass(frozen=True)
class Graph:
    name: str
    sites: int
    edges: tuple


DIMER = Graph("dimer", 2, ((0, 1, 1),))
SQUARE = Graph("square", 4, ((0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1)))
TORUS = Graph("torus", 4, tuple((i, j, 2) for i, j, t in SQUARE.edges))


@lru_cache(None)
def kinetic(graph, number, nu, step, positive):
    """One spin sector of exp[-d(T-nu N)], with optional absolute hopping."""
    basis = states(graph.sites, number)
    num, den = nu.numerator, nu.denominator
    matrix = []
    for mask in basis:
        row = [0] * len(basis)
        row[basis.index(mask)] = num * number
        for i, j, t in graph.edges:
            a, b = 1 << i, 1 << j
            if bool(mask & a) != bool(mask & b):
                source = i if mask & a else j
                target = j if mask & a else i
                sign = phase(mask, source) * phase(mask ^ (1 << source), target)
                row[basis.index(mask ^ a ^ b)] += den * (abs(t) if positive else t * sign)
        matrix.append([step.numerator * a for a in row])
    return exp_floor(matrix, den * step.denominator)


@dataclass
class Block:
    """Square integer matrix and common entrywise error, both scaled."""

    center: list
    error: int

    def __matmul__(self, other):
        a, b = self.center, other.center
        ea, eb = self.error, other.error
        cols = list(zip(*b))
        row_norm = max(sum(map(abs, row)) for row in a)
        col_norm = max(sum(map(abs, col)) for col in cols)
        raw_err = row_norm * eb + col_norm * ea + len(a) * ea * eb
        out = [[sum(x * y for x, y in zip(row, col)) // SCALE
                for col in cols] for row in a]
        return Block(out, raw_err // SCALE + 2)

    def power(self, n):
        if n <= 0:
            raise ValueError("Require positive power")
        if n == 1:
            return self
        half = self.power(n // 2)
        square = half @ half
        return square @ self if n % 2 else square


def half_blocks(graph, g, nu, step, half_slices, positive):
    """Asymmetric KD half-products in sectors of fixed up/down counts."""
    sites = graph.sites
    kernels = [kinetic(graph, i, nu, step, positive) for i in range(sites + 1)]
    factors = [exp_floor([[-g * s * step.numerator]], 2 * step.denominator)[0][0]
               for s in range(sites + 1)]
    bound = max(abs(v) for kernel in kernels for row in kernel for v in row)
    bound = max(bound, *map(abs, factors))
    # Each entry is the product of three rounded factors. Bound the
    # product error by the binomial expansion, then allow for flooring.
    error = ((bound + 2)**3 - bound**3) // SCALE**2 + 2
    blocks = {}
    for up, down in product(range(sites + 1), repeat=2):
        basis = list(product(states(sites, up), states(sites, down)))
        d = [factors[(a ^ b).bit_count()] for a, b in basis]
        size = len(kernels[down])
        kernel = [[kernels[up][i // size][j // size] *
                   kernels[down][i % size][j % size] * factor // SCALE**2
                   for j, factor in enumerate(d)] for i in range(len(basis))]
        blocks[up, down] = Block(kernel, error).power(half_slices)
    return blocks


def links(sites, up, down, kind):
    """Nonzero insertion matrix entries (row, column, sign).

    In pair sectors the global Klein factor cancels with its adjoint.
    For a single hard-core particle use the up spin, with all signs +.
    """
    pair = kind in ("pair", "eta", "abs_pair")
    low = list(product(states(sites, up - 1), states(sites, down - pair)))
    index = {state: j for j, state in enumerate(low)}
    high = product(states(sites, up), states(sites, down))
    for column, (a, b) in enumerate(high):
        for i in range(sites):
            bit = 1 << i
            if a & bit and (not pair or b & bit):
                target = a ^ bit, b ^ bit if pair else b
                sign = phase(a, i) * phase(b, i) if kind in ("pair", "eta") else 1
                if kind == "eta":
                    sign *= (-1)**i
                yield index[target], column, sign


def trace_interval(low, high, insertion):
    """Enclose Tr(low insertion high insertion^T) in units of SCALE^-2."""
    c, r = 0, 0
    for p, k, s in insertion:
        for q, l, t in insertion:
            x, y = low.center[q][p], high.center[k][l]
            c += x * y * s * t
            r += abs(x) * high.error + abs(y) * low.error + low.error * high.error
    return c - r, c + r


def total(blocks, sites, kind):
    lo, hi = 0, 0
    for (u, v), high in blocks.items():
        if kind in ("partition", "particles"):
            low = high
            insertion = [(i, i, 1) for i in range(len(high.center))]
        else:
            low = blocks.get((u - 1, v - (kind in ("pair", "eta", "abs_pair"))))
            if low is None:
                continue
            insertion = list(links(sites, u, v, kind))
        left, right = trace_interval(low, high, insertion)
        weight = u + v if kind == "particles" else 1
        lo += weight * left
        hi += weight * right
    return F(lo, SCALE**2), F(hi, SCALE**2)


def divide(interval, lower, upper, factor):
    a, b = interval
    assert 0 < a <= b and 0 < lower <= upper
    return a / (factor * upper), b / (factor * lower)


def sqrt_upper(q):
    return F(isqrt(q.numerator * SCALE**2 // q.denominator) + 1, SCALE)


def evaluate(graph, g, nu, step=F(1, 20), half_slices=100):
    a = graph.sites
    fermion = half_blocks(graph, g, nu, step, half_slices, False)
    majorant = half_blocks(graph, g, nu, step, half_slices, True)
    z = total(fermion, a, "partition")
    n = divide(total(fermion, a, "particles"), *z, a)
    p = divide(total(fermion, a, "pair"), *z, a)
    eta = divide(total(fermion, a, "eta"), *z, a)
    m = total(majorant, a, "single")
    half_bound = m[1] / z[0] * sqrt_upper(F(1, a))
    zh = total(majorant, a, "partition")
    ph = divide(total(majorant, a, "abs_pair"), *zh, a)
    num = tuple(zi * (1 + pi) for zi, pi in zip(z, p))
    den = tuple(zi * (1 + pi) for zi, pi in zip(zh, ph))
    acceptance = divide(num, *den, 1)
    return dict(Z=z, density=n, pair=p, eta=eta, majorant_trace=m,
                half_bound=half_bound, acceptance=acceptance)


def probability(half_bound, draws, threshold):
    return min(F(1), half_bound * sqrt_upper(F(draws) / threshold))


def decimal_edge(q, upward, digits=17):
    """Outward decimal rounding for positive rationals."""
    scale = 10**digits
    x = q * scale
    y = -(-x.numerator // x.denominator) if upward else x.numerator // x.denominator
    return f"{y // scale}.{y % scale:0{digits}d}"


def matched_nu(graph, g, digits=6):
    """Round the potential at density 3/4 by exact bisection on half-grid points."""
    sites = graph.sites
    blocks = half_blocks(graph, g, F(0), F(1, 20), 100, False)
    coeff = []
    for (u, v), high in blocks.items():
        insertion = [(i, i, 1) for i in range(len(high.center))]
        low, top = trace_interval(high, high, insertion)
        coeff.append((u + v, low, top))
    # Density is strictly increasing. Use exp(nu)^(beta*N) as a
    # certified fugacity for each number sector.
    scale = 10**digits
    left, right = -scale + 1, -1
    while left < right:
        mid = (left + right) // 2
        x = exp_floor([[2 * mid + 1]], 2 * scale)[0][0]
        lo, hi = 0, 0
        for n, under, over in coeff:
            factor = 4 * n - 3 * sites
            den = SCALE**(10 * (2 * sites - n))
            lower = factor * under * (x - 2)**(10 * n) * den
            upper = factor * over * (x + 2)**(10 * n) * den
            lo += min(lower, upper)
            hi += max(lower, upper)
        if hi < 0:
            left = mid + 1
        elif lo > 0:
            right = mid
        else:
            raise ArithmeticError("Bisection unresolved")
    if not -scale + 1 < left < -1:
        raise ValueError("Density target could be outside the search range")
    return F(left, scale)


def settings(graph):
    for g, nu in ((10, F("-0.226249")), (5, F("-0.300000"))):
        yield g, nu, "reference"
        yield g, matched_nu(graph, g), "matched"


def rows():
    for graph in (DIMER, SQUARE, TORUS):
        for g, nu, setting in settings(graph):
            result = evaluate(graph, g, nu)
            r = dict(graph=graph.name, setting=setting, U=-g, nu=f"{float(nu):.6f}",
                     beta=10, step="0.05")
            for key in ("Z", "density", "pair", "eta", "majorant_trace", "acceptance"):
                lo, hi = result[key]
                r[key + "_lo"] = decimal_edge(lo, False)
                r[key + "_hi"] = decimal_edge(hi, True)
            b = result["half_bound"]
            r["half_bound_hi"] = decimal_edge(b, True)
            overlap = min(F(1), b * sqrt_upper(1 / result["pair"][0]))
            r["overlap_hi"] = decimal_edge(overlap, True)
            for draws in (10**4, 10**8):
                for name, threshold in (("abs", F("0.000024")), ("rel", result["pair"][0] / 10000),
                                        ("half", result["pair"][0] / 2)):
                    cap = probability(b, draws, threshold)
                    r[f"prob_{name}_{draws}_hi"] = decimal_edge(cap, True)
            yield r


if __name__ == "__main__":
    with (HERE / "certificates.csv").open("w", newline="", encoding="utf-8") as file:
        writer = None
        for row in rows():
            if writer is None:
                writer = csv.DictWriter(file, list(row), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
            print(row["graph"], row["U"], row["density_lo"], row["pair_lo"],
                  row["half_bound_hi"], row["prob_abs_100000000_hi"], flush=True)
