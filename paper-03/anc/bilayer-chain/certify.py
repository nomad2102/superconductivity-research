"""Integer enclosures for the open-chain midpoint, affinity and its decay rate."""

import csv
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "bilayer-hopping"))
import hopping as hp

S = hp.SCALE
d = F(1, 20)
H = 100
CASES = tuple(product((3, 4, 5), (10, 5)))


def chain(a):
    return hp.Graph("chain", a, tuple((i, i+1, 1) for i in range(a-1)))


def scalar(x):
    return hp.Block(hp.exp_floor([[x.numerator]], x.denominator), 2)


def multiply(block, factor):
    t, f = factor.center[0][0], factor.error
    b = max(abs(x) for row in block.center for x in row)
    error = (b*f + abs(t)*block.error + f*block.error)//S + 2
    return hp.Block([[x*t//S for x in row] for row in block.center], error)


def half_zero(a, g, h=H):
    """At nu=0 form the half-products once, reusing spin-exchange symmetry."""
    k = [hp.kinetic(chain(a), n, F(0), d, False) for n in range(a+1)]
    factor = scalar(-g*d/2)
    onsite = [hp.Block([[S]], 0)] + [factor.power(s) for s in range(1, a+1)]
    b = max(S, *(abs(x) for m in k for row in m for x in row))
    e = max(x.error for x in onsite)
    error = ((b+2)**2*(b+e) - b**3)//S**2 + 2
    blocks = {}
    for u in range(a+1):
        for v in range(u+1):
            nu, nv = len(k[u]), len(k[v])
            masks = product(hp.states(a, u), hp.states(a, v))
            diag = [onsite[(i ^ j).bit_count()].center[0][0] for i, j in masks]
            matrix = [[k[u][i//nv][j//nv]*k[v][i%nv][j%nv]*x//S**2
                       for j, x in enumerate(diag)] for i in range(nu*nv)]
            block = blocks[u, v] = hp.Block(matrix, error).power(h)
            if u != v:
                p = [i*nv + j for j in range(nv) for i in range(nu)]
                swapped = [[block.center[i][j] for j in p] for i in p]
                blocks[v, u] = hp.Block(swapped, block.error)
    return blocks


def at_potential(blocks, nu, h=H):
    y = scalar(d*nu)
    return {(u, v): multiply(block, y.power(h*(u+v))) if u+v else block
            for (u, v), block in blocks.items()}


def match(blocks, a):
    """Certify the nearest 10^-6 potential for density 3/4 at beta=10."""
    terms = []
    for (u, v), b in blocks.items():
        ins = [(i, i, 1) for i in range(len(b.center))]
        terms.append((u+v, *hp.trace_interval(b, b, ins)))
    scale = 10**6
    left, right = -scale+1, -1
    while left < right:
        mid = (left+right)//2
        y = scalar(F(2*mid+1, 2*scale))
        lo = hi = 0
        for n, l, r in terms:
            factor = y.power(10*n) if n else hp.Block([[S]], 0)
            x, e = factor.center[0][0], factor.error
            assert l > 0 and x > e
            z = 4*n-3*a
            endpoints = z*l*(x-e), z*r*(x+e)
            lo += min(endpoints)
            hi += max(endpoints)
        if hi < 0:
            left = mid+1
        elif lo > 0:
            right = mid
        else:
            raise ArithmeticError("Indeterminate filling")
    assert -scale+1 < left < -1
    return F(left, scale)


def end_trace(blocks, a, pair):
    lo = hi = 0
    for (u, v), high in blocks.items():
        low = blocks.get((u-1, v-int(pair)))
        if low is None:
            continue
        masks = list(product(hp.states(a, u), hp.states(a, v)))
        kind = "abs_pair" if pair else "single"
        # Retain exactly those links which remove a particle at the left end.
        targets = list(product(hp.states(a, u-1), hp.states(a, v-int(pair))))
        ins = [(i, j, s) for i, j, s in hp.links(a, u, v, kind)
               if masks[j][0] ^ targets[i][0] == 1]
        l, r = hp.trace_interval(low, high, ins)
        lo += l
        hi += r
    return F(lo, S**2), F(hi, S**2)


def root(q, upper):
    return F(isqrt(q.numerator*S**2//q.denominator)+int(upper), S)


@lru_cache(None)
def log_small(x):
    """Outward bounds for log(x), 1 <= x <= 2, via twice atanh."""
    assert 1 <= x <= 2
    w = (x-1)/(x+1)
    lo = w.numerator*S//w.denominator
    hi = lo+1
    a, b = lo, hi
    total_lo = total_hi = 0
    for k in range(49):
        total_lo += a//(2*k+1)
        total_hi += b//(2*k+1)+1
        a = a*lo**2//S**2
        b = b*hi**2//S**2+1
    # The positive tail is bounded by twice the first omitted power.
    return F(2*total_lo, S), F(2*(total_hi+2*b), S)


def logarithm(x):
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**k:
        k -= 1
    low, high = log_small(x/F(2)**k)
    terms = [k*y for y in log_small(F(2))]
    return low+min(terms), high+max(terms)


def energy(block, h=H):
    """Collatz-Wielandt on a positive half-product, retaining integer error."""
    x = [S]*len(block.center)
    for _ in range(256):
        y = [sum(a*b for a, b in zip(row, x)) for row in block.center]
        e = block.error*sum(x)
        lo = min(F(t-e, s*S) for s, t in zip(x, y))
        hi = max(F(t+e, s*S) for s, t in zip(x, y))
        if 0 < lo and hi-lo <= lo*F(1, 10**21):
            break
        scale = max(y)
        x = [max(1, t*S//scale) for t in y]
    if lo <= 0:
        raise ArithmeticError("No positive spectral lower limit")
    return -logarithm(hi)[1]/(h*d), -logarithm(lo)[0]/(h*d)


def rates(blocks, nu):
    e = {k: energy(b) for k, b in blocks.items() if k[0] >= k[1]}
    e.update({(v, u): value for (u, v), value in e.items()})
    def delta(k, side):
        base = min(x[1-side] for x in e.values())
        return min(x[side]+e[u-1, v-k][side] for (u, v), x in e.items()
                   if u and v >= k) - 2*base
    s, p = (tuple(delta(k, j) for j in (0, 1)) for k in (0, 1))
    # Shift nu to the crossing of the (1,1) and (2,2) Perron energies.
    shift = tuple((e[2, 2][j]-e[1, 1][1-j])/2 for j in range(2))
    crossing = tuple(nu+x for x in shift)
    e = {k: tuple(b[j]-sum(k)*shift[1-j] for j in range(2))
         for k, b in e.items()}
    other = [b for k, b in e.items() if k not in ((1, 1), (2, 2))]
    margin = tuple(min(b[j] for b in other)-e[1, 1][1-j] for j in range(2))
    assert margin[0] > 0
    return dict(single_gap=s, pair_gap=p,
                affinity_rate=((2*s[0]-p[1])/4, (2*s[1]-p[0])/4),
                nu_star=crossing, sector_margin=margin,
                fixed_density_rate=tuple(delta(0, j)/2 for j in range(2)))


def bounds(blocks, a):
    z = hp.total(blocks, a, "partition")
    def normalized(kind):
        return hp.divide(hp.total(blocks, a, kind), *z, a)
    pair = normalized("pair")
    majorant = normalized("abs_pair")
    accept = hp.divide(tuple(1+t for t in pair), *(1+t for t in majorant), 1)
    end = hp.divide(end_trace(blocks, a, True), *z, a)
    lower = end_trace(blocks, a, False)[0]/z[1]*root(F(1, a), False)
    upper = hp.total(blocks, a, "single")[1]/z[0]*root(F(1, a), True)
    affinity = lower/root(pair[1], True), upper/root(pair[0], False)
    return dict(Z=z, density=normalized("particles"), pair=pair,
                end_pair=end, abs_pair=majorant, acceptance=accept,
                half_moment=(lower, upper), affinity=affinity)


def record(a, g):
    zero = half_zero(a, g)
    nu = match(zero, a)
    blocks = at_potential(zero, nu)
    result = bounds(blocks, a)
    result.update(rates(blocks, nu))
    assert result["affinity_rate"][0] > F(g, 4*a)
    assert result["fixed_density_rate"][0] > F(g, 4*a)
    row = dict(sites=a, U=-g, nu=f"{float(nu):.6f}", beta=10, step="0.05")
    for name, (lo, hi) in result.items():
        assert lo <= hi and (name == "nu_star" or lo > 0)
        for suffix, x, up in (("_lo", lo, False), ("_hi", hi, True)):
            row[name+suffix] = (hp.decimal_edge(x, up, 20) if x >= 0
                                else "-"+hp.decimal_edge(-x, not up, 20))
    for n in (10**4, 10**8):
        for key, q in (("abs", F("0.000024")), ("half", result["pair"][0]/2)):
            cap = hp.probability(result["half_moment"][1], n, q)
            row[f"prob_{key}_{n}_hi"] = hp.decimal_edge(cap, True)
    # A necessary draw count to reach half the mean with probability >= 1/2.
    needed = 1/(8*result["affinity"][1]**2)
    row["draws_needed_lo"] = -(-needed.numerator//needed.denominator)
    return row


if __name__ == "__main__":
    with (HERE/"certificates.csv").open("w", newline="", encoding="utf-8") as file:
        for i, case in enumerate(CASES):
            row = record(*case)
            if not i:
                writer = csv.DictWriter(file, list(row), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
            file.flush()
            print(case, row["nu"], row["pair_lo"], row["affinity_rate_lo"],
                  row["draws_needed_lo"], flush=True)
