"""Integer enclosures. Values are multiples of 1/Q unless explicitly rational."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from models import KB, require

BITS = 88
Q = 1 << BITS


def up(a, b):
    return -((-a)//b)


def fixed(r):
    n, d = r.as_integer_ratio()
    return (n << BITS)//d, up(n << BITS, d)


def pi_bounds():
    # Machin's identity, alternating arctangent series stopped at adjacent terms.
    def atan(k):
        first = sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(24))
        return first, first+F(1, 49*k**49)
    a, b = atan(5)
    c, d = atan(239)
    return fixed(16*a-4*d)[0], fixed(16*b-4*c)[1]


PI_LO, PI_HI = pi_bounds()


def sqrt_up(y):
    return isqrt(y-1)+1 if y else 0


@lru_cache(maxsize=4)
def sines(m):
    """Lower sin(pi*j/m), j = 0,...,2m-1, with one uniform error."""
    require(m >= 2 and (m & (m-1)) == 0, "Time slices must be a power of two")
    cl = ch = 0  # cos(pi/2)
    for _ in range(m.bit_length()-2):
        cl = isqrt((Q+cl)*Q//2)
        ch = sqrt_up((Q+ch)*Q//2)
    sl = isqrt(Q*Q-ch*ch)
    sh = sqrt_up(Q*Q-cl*cl)
    # Propagate both coordinates through the first quadrant.
    xl, xh, yl, yh = Q, Q, 0, 0
    lower, upper = [0], [0]
    for _ in range(1, m//2):
        xl, xh, yl, yh = (max(0, (xl*cl-yh*sh)//Q), up(xh*ch-yl*sl, Q),
                          (xl*sl+yl*cl)//Q, min(Q, up(xh*sh+yh*ch, Q)))
        lower.append(yl)
        upper.append(yh)
    lower = lower+[Q]+lower[:0:-1]
    upper = upper+[Q]+upper[:0:-1]
    error = max(b-a for a, b in zip(lower, upper, strict=True))
    return lower+[-a for a in upper], error


def exp_minus(x):
    """Enclose exp(-x), using the alternating series. Here 0 <= x <= 1/8."""
    require(0 <= x <= F(1, 8), "Exponential range")
    term = total = F(1)
    for k in range(1, 18):
        term *= -x/k
        total += term
    return fixed(total)[0], fixed(total-term)[1]


def price_table(z_values, m):
    """Integers below the prices on the left grid, and a uniform error."""
    costs = [[] for _ in range(m)]
    err = 0
    for z in z_values:
        lo, hi = exp_minus(z/m)
        require(0 < lo <= hi <= Q, "Exponential bound")
        powers = [Q]
        for _ in range(2*m):
            powers.append((powers[-1]*lo) >> BITS)
        # Every power is low by <= 2m * (hi-lo+1) units, by induction.
        width = 2*m*(hi-lo+1)
        den = Q-powers[-1]
        require(den > width, "Small energy")
        a = fixed(z*Q/den)[0]
        b = fixed(z*Q/(den-width))[1]
        # The two powers are each <= Q. Round the product down once.
        err = max(err, 2*(b-a)+up(2*width*b, Q)+1)
        for q, row in enumerate(costs):
            row.append((a*(powers[m-q]+powers[m+q])) >> BITS)
    return costs, err


def fill(cost, order, capacity, mass):
    value = 0
    for k in order:
        if mass <= capacity[k]:
            return (value+mass*cost[k]) >> BITS
        value += capacity[k]*cost[k]
        mass -= capacity[k]
    raise ValueError("Insufficient capacity")


def lags(step, error, count):
    """Enclose Fourier integrals of the true left staircase via its jumps."""
    m = len(step)
    sine, width = sines(m)
    total = sum(step)
    out = [(total//m, up(total, m)+error)]
    jumps = [b-a for a, b in zip(step, step[1:])]
    require(min(jumps) >= 0, "Nonmonotone lower staircase")
    radius = width*sum(jumps)
    for k in range(1, count):
        center = sum(a*sine[(k*j) % (2*m)] for j, a in enumerate(reversed(jumps), 1))
        lo = center//(k*(PI_HI if center >= 0 else PI_LO))
        hi = up(center+radius, k*(PI_LO if center+radius >= 0 else PI_HI))
        out.append((lo-error, hi+error))
    return out


def envelopes(panel, temp, n, m, stress=(0,)):
    """Pointwise integer minimizers, sharing one order across all pairs."""
    costs, err = price_table([e/(2*KB*temp) for e in panel.energy], m)
    tasks = {}
    largest = max(map(max, costs))
    for pair, flow in panel.pairs.items():
        for pct in stress:
            delta = F(pct, 100)
            require(0 <= delta < 1, "Unsupported uncertainty")
            caps = [fixed(x*(1+delta)) for x in panel.capacity(pair)]
            mass, ceiling = fixed(sum(flow)*(1-delta))
            # Truncate a lower-price optimizer to the true capacities, refill
            # the deficit arbitrarily. Feasibility holds by construction.
            deficit = ceiling-mass+sum(b-a for a, b in caps)
            radius = 1+up(deficit*largest+ceiling*err, Q)
            tasks[pct, pair] = ([b for a, b in caps], mass, radius, [])
    for row in costs:
        order = sorted(range(len(row)), key=row.__getitem__)
        for capacity, mass, _, step in tasks.values():
            step.append(fill(row, order, capacity, mass))
    scalar = {pair: [(step[0], step[0]+radius)]+[(0, 0)]*(2*n-1)
              for (pct, pair), (_, _, radius, step) in tasks.items() if pct == 0}
    variable = {pct: {pair: lags(tasks[pct, pair][3], tasks[pct, pair][2], 2*n)
                      for pair in panel.pairs} for pct in stress}
    return scalar, variable


def transfer(panel, temp, n):
    """Bounds for R0, C and the nonnegative line transfers at each lag."""
    require(temp > 0 and n > 0, "Invalid grid")
    y = []
    for e in panel.energy:
        t = (e*Q/(2*KB*temp))**2
        y.append((fixed(t/PI_HI**2)[0], fixed(t/PI_LO**2)[1]))
    C = []
    for row, d in zip(panel.rows, panel.dos, strict=True):
        weights = list(map(fixed, row))
        low = sum(a*u for (a, b), (u, v) in zip(y, weights, strict=True))
        high = sum(b*v for (a, b), (u, v) in zip(y, weights, strict=True))
        C.append((F(low, Q*Q*d), F(high, Q*Q*d)))
    table = [([Q]*len(y), [Q]*len(y))]
    for k in range(1, 2*n):
        lag = Q*k*k
        table.append(([(a << BITS)//(lag+a) for a, b in y],
                      [up(b << BITS, lag+b) for a, b in y]))
    return panel.r0, (max(c[0] for c in C), max(c[1] for c in C)), table


def moments(table, values):
    weights = list(map(fixed, values))
    require(len(table[0][0]) == len(values) and all(a >= 0 for a, b in weights), "Bad quadrature")
    a, b = zip(*weights)
    return [(sum(x*y for x, y in zip(a, low)) >> BITS,
             up(sum(x*y for x, y in zip(b, high)), Q)) for low, high in table]


def original_tail(c, n):
    def s(k):
        return F(k+1, k*k)
    a = max((s(n-i)+s(n+i+1))/(2*i+1) for i in range(n))
    b = F(2, 2*n+1)
    return c*c*a*b, c*b/n


def mixed_square(c, r0, n):
    """Squared mixed-block norm via a scalar matrix of band-block bounds."""
    limit = fixed(r0)[1]
    maximum = fixed(c)[1]
    f = [0]+[min(limit, up(maximum, k*k)) for k in range(1, 3*n)]
    finite = 0
    rest = F(0)
    for i in range(n):
        p = 2*i+1
        finite += sum(up((f[j-i]+f[j+i+1])**2, p*(2*j+1)) for j in range(n, 2*n))
        k = 2*n-i
        rest += F(3+k, 3*k**4*p*(4*n+1))
    return F(finite, Q*Q)+4*c*c*rest


def top2(head, mixed2, tail, upper):
    """Outward enclosure of the scalar two-by-two tail map on rational inputs."""
    rad = (head-tail)**2 + 4*mixed2
    a, b = rad.as_integer_ratio()
    v = isqrt((a << (2*BITS))//b)
    return (head+tail+F(v+int(upper), Q))/2
