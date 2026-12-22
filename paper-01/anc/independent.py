"""Second check of witnesses.json, using the original matrix and exact integers.

Run python -B independent.py from this directory. No generator or first
verifier is imported. Lemma 1 in the accompanying paper proves the
monotonicity of the extended row ratios from N onward.
"""
from fractions import Fraction as Q
import json
from math import lcm
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pi_interval():
    # arctan(1/2) + arctan(1/3) = pi/4 by the tangent addition formula.
    # An even number of terms gives a lower bound, an odd number an upper.
    def partial(n):
        return 4 * sum(Q((-1)**k, (2*k+1) * d**(2*k+1))
                       for k in range(n) for d in (2, 3))
    return partial(28), partial(29)


def matrix_rows(x, last_row, last_col):
    """Return D and a generator for D sqrt(p_i p_m) K[i,m], 0 <= m <= last_col."""
    scale, shift = (1, 0) if x is None else (x, x*x)
    f = [Q(0)] + [Q(scale, j*j + shift) for j in range(1, last_row + last_col + 2)]
    D = lcm(*(z.denominator for z in f))
    a = [z.numerator * (D // z.denominator) for z in f]

    def rows():
        loss = 0
        for i in range(last_row + 1):
            loss += 2*a[i]
            row = [a[abs(i-m)] + a[i+m+1] for m in range(last_col + 1)]
            row[i] -= loss
            yield row
    return D, rows()


def trial(x, y):
    require(type(y) is list and all(type(v) is int for v in y) and any(y), "bad trial")
    D, rows = matrix_rows(x, len(y)-1, len(y)-1)
    form = sum(y[i] * sum(a*b for a, b in zip(row, y, strict=True))
               for i, row in enumerate(rows))
    norm2 = sum((2*i+1)*v*v for i, v in enumerate(y))
    return Q(form, D * norm2)


def row_bound(x, w):
    require(type(w) is list and len(w) >= 2 and all(type(v) is int for v in w)
            and min(w) == w[-1] > 0, "bad weights")
    N = len(w)-1
    M = 3*N
    D, rows = matrix_rows(x, N, M)
    L = Q(1) if x is None else x
    # Clear all odd denominators in w_m / p_m without rounding.
    P = lcm(*range(1, 2*M+2, 2))
    z = [w[min(m, N)] * (P // (2*m+1)) for m in range(M+1)]
    # Check the junction at N as well. Beyond it z_m = P*w_N/(2m+1)
    # is convex. Thus z_{i-j} + z_{i+j} >= 2*z_i when j <= i, so
    # each transfer has nonnegative coefficient in every full row.
    require(all(z[i-1] + z[i+1] >= 2*z[i] for i in range(1, N+1)),
            "nonconvex row weights")
    bounds = []
    for i, row in enumerate(rows):
        integer = sum(a*b for a, b in zip(row, z, strict=True))
        # For m > M the two positive transfers are both <= L/(m-i)^2.
        # Dividing their sum by 2m+1 gives <= L/(m-i)^3. Integrate
        # from M-i through infinity and include the weight ratio.
        tail = L * w[-1] / (2*(M-i)**2 * w[i])
        bounds.append(Q(integer, D*P*w[i]) + tail)
    return max(bounds)


def check(data):
    pi_lo, pi_hi = pi_interval()
    lower = trial(Q(120557, 100000), data["area_trial"]) / pi_hi
    require(lower > Q(2308678, 10**7), "area lower bound")
    # x >= 16: use the row at i=0 for constant weights. For j <= 16
    # use f_j <= 1/16, then f_j <= 1/(2j) by AM-GM. The coefficients
    # are <= 4/(3j), and sum_{j>16} 1/j^2 <= 1/16 by integration.
    cap = Q(4, 3) * (sum(Q(1, 16*j) for j in range(1, 17)) + Q(1, 32))
    previous = None
    for raw_x, w in data["samples"]:
        require(type(raw_x) is str, "expected a rational string")
        x = Q(raw_x)
        require((x == 0 if previous is None else previous < x) and x <= 16,
                "cover must increase from zero")
        endpoint = row_bound(x, w)
        if previous is not None:
            # |f_j''| <= 2/j^3 directly from Re(1/(x+ij)). The secant
            # remainder, absolute row estimate and zeta(3) <= 3/2 give
            # (2/8) * 4 * (3/2) = 3/2 as the interpolation coefficient.
            cap = max(cap, max(last_bound, endpoint) + Q(3, 2)*(x-previous)**2)
        previous, last_bound = x, endpoint
    require(previous == 16, "cover must end at 16")
    upper = cap / pi_lo
    require(lower <= upper < Q(2308680, 10**7), "area upper bound")

    g_lo = trial(None, data["gamma_trial"])
    g_hi = row_bound(None, data["gamma_upper"])
    a, b = Q(13181401, 10**7), Q(13181403, 10**7)
    require((2*pi_hi*Q(1827262, 10**7))**2 < a < g_lo <= g_hi < b
            < (2*pi_lo*Q(1827263, 10**7))**2, "gamma or moment enclosure")
    print("Verified", len(data["samples"])-1, "intervals and the unbounded range")
    print("Area bounds (approximate display)", float(lower), float(upper))
    print("Gamma bounds (approximate display)", float(g_lo), float(g_hi))


if __name__ == "__main__":
    check(json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8")))
