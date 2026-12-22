"""Integer interval certificate for a square with one attractive edge.

Run with stock Python 3.11+ beside the bilayer-chain and bilayer-hopping
directories. No numerical eigensolver is required.
"""

import csv
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "bilayer-chain"))
from certify import hp, logarithm, root

S = hp.SCALE
D = F(1, 20)
G = 10
Z = F("0.056")
M = 4096
ACTIVE = (0, 1)  # edge 0--1 of the four-cycle, rungs 0--3, 1--2
BLOCKS = tuple(product(range(5), repeat=2))


class Interval(NamedTuple):
    lo: F
    hi: F

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def scale(self, x):
        a, b = self.lo * x, self.hi * x
        return Interval(min(a, b), max(a, b))

    def __mul__(self, other):
        assert self.lo >= 0 and other.lo >= 0
        return Interval(self.lo * other.lo, self.hi * other.hi)

    def __truediv__(self, other):
        assert self.lo >= 0 and other.lo > 0
        return Interval(self.lo / other.hi, self.hi / other.lo)

    def log(self):
        assert self.lo > 0
        return Interval(logarithm(self.lo)[0], logarithm(self.hi)[1])


def exp(x):
    c = hp.exp_floor([[x.numerator]], x.denominator)[0][0]
    return Interval(F(c-2, S), F(c+2, S))


def onsite(z):
    q = exp(-D * G / 2)
    p2 = Interval(F(1), F(1)) - q*q
    p = Interval(root(p2.lo, False), root(p2.hi, True))
    a, b = exp(abs(z)), exp(-abs(z))
    c = (a+b).scale(F(1, 2))
    s = (a-b).scale(F(1, 2)) * p if z else Interval(F(0), F(0))
    values = (c-s, q*c, c+s)
    return values if z >= 0 else values[::-1]


def basis(u, v):
    return list(product(hp.states(4, u), hp.states(4, v)))


def transfer(u, v, z):
    """S(z) at nu=0 with physical hopping signs. Chemical shifts come later."""
    weights = onsite(z)
    diag = []
    error = 2
    for a, b in basis(u, v):
        n = [(a >> i & 1) + (b >> i & 1) for i in ACTIVE]
        value = weights[n[0]] * weights[n[1]]
        lower = int(S * value.lo)
        diag.append(lower)
        error = max(error, int(S * value.hi) + 1 - lower)
    up, down = (hp.kinetic(hp.SQUARE, n, F(0), D, False) for n in (u, v))
    size = len(down)
    center = [[up[i//size][j//size]*down[i%size][j%size]*d//S**2
               for j, d in enumerate(diag)] for i in range(len(diag))]
    # Bound the error in the product of three factors, then include flooring.
    bound = max(*diag, *(abs(x) for k in (up, down) for row in k for x in row))
    radius = ((bound+error)**3 - bound**3)//S**2 + 2
    return hp.Block(center, radius)


def trace(block):
    c = sum(row[i] for i, row in enumerate(block.center))
    r = len(block.center) * block.error
    return Interval(F(c-r, S), F(c+r, S))


def spectrum(block, m=M):
    """Log root, lower bound on leading normalized weight, scaled m-th power."""
    assert m > 0 and m & (m-1) == 0
    shift = Interval(F(0), F(0))
    for _ in range(m.bit_length()-1):
        squared = block @ block
        # Rescale exactly by S/c to avoid underflow in small sectors.
        c = max(abs(x) for row in squared.center for x in row)
        assert c > 0
        block = hp.Block([[x*S//c for x in row] for row in squared.center],
                         squared.error*S//c + 2)
        shift = shift.scale(2) + Interval(*logarithm(F(c, S)))
    t = trace(block)
    purity = trace(block @ block) / (t*t)
    # With positive eigenvalues the largest normalized weight is between
    # the sum of their squares and one. Similarity to a symmetric matrix suffices.
    assert 0 < purity.lo <= 1
    top = Interval(purity.lo, F(1))
    ell = (shift + (t*top).log()).scale(F(1, m))
    return ell, purity.lo, block


def insertion():
    low, high = basis(1, 1), basis(2, 2)
    active = sum(1 << i for i in ACTIVE)
    return [(i, j, s) for i, j, s in hp.links(4, 2, 2, "pair")
            if (low[i][0] ^ high[j][0]) & active]


def squared_overlap(low, high):
    """Enclose |<1,1|B|2,2>|^2 for the two leading symmetrized eigenvectors."""
    _, p, a = low
    _, q, b = high
    assert min(p, q) > F(1, 2)  # both roots are simple
    numerator = Interval(*hp.trace_interval(a, b, insertion())).scale(F(1, 2*S**2))
    average = numerator / (trace(a)*trace(b))
    # B commutes with D(0). The normalized trace thus averages squares in
    # orthonormal eigenbases. Each lies in [0,2] by the triangle inequality.
    error = 2*(1-p*q)
    return Interval(average.lo-error, average.hi+error)


def certificate():
    spectra = {(u, v, z): spectrum(transfer(u, v, z))
               for u, v in BLOCKS if u >= v for z in (0, Z, -Z)}

    def ell(n, z):
        return spectra[max(n), min(n), z][0]

    a, b = (1, 1), (2, 2)
    nu = (ell(a, 0)-ell(b, 0)).scale(1/(2*D))

    def shifted(n, z):
        return ell(n, z) + nu.scale(D*sum(n))

    star = shifted(a, 0)
    others = [shifted(n, 0) for n in BLOCKS if n not in (a, b)]
    runner = Interval(max(x.lo for x in others), max(x.hi for x in others))
    gap = (star-runner).scale(1/D)
    assert gap.lo > F("0.3746")
    amplitude = squared_overlap(spectra[1, 1, 0], spectra[2, 2, 0])
    assert amplitude.lo > 0
    # At this crossing Lambda = 2 ell_* and the two leading states have
    # equal partition weights. No other block attains ell_*.
    base = star.scale(2)
    j0 = {n: shifted(n, Z)+shifted(n, -Z)-base for n in BLOCKS}
    j1 = {(u, v): shifted((u, v), -Z)+shifted((u-1, v-1), Z)-base
          for u, v in BLOCKS if min(u, v) >= 1}
    for values, winner in ((j0, a), (j1, b)):
        assert values[winner].lo > max(x.hi for n, x in values.items() if n != winner)
    exponent = (j0[a]+j1[b]).scale(-1/(2*D))
    assert exponent.lo > F("0.42064")
    return dict(nu_star=nu, other_sector_gap=gap, overlap_squared=amplitude,
                P_limit=amplitude.scale(F(1, 2)), J0=j0[a], J1=j1[b],
                draw_rate=exponent)


def rows():
    def edge(x, up):
        if x < 0:
            return "-"+hp.decimal_edge(-x, not up, 14)
        return hp.decimal_edge(x, up, 14)

    for label, value in certificate().items():
        yield label, edge(value.lo, False), edge(value.hi, True)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    data = list(rows())
    with (HERE/"certificates.csv").open("w", newline="", encoding="utf-8") as file:
        csv_out = csv.writer(file, lineterminator="\n")
        csv_out.writerow(("quantity", "lower", "upper"))
        csv_out.writerows(data)
    for row in data:
        print(*row)
