"""Two-sided eigenvalue enclosures for congruent head matrices."""
from fractions import Fraction as F
from operator import mul

from bounds import Q, up
from models import require


def assemble(rows, pair_lags, dos, pct=0):
    """Enclose A = sqrt(G) K sqrt(G) without square roots, G_in = d_i p_n."""
    n = len(rows[0])//2
    b = len(dos)
    size = n*b
    require(all(type(d) is int and d > 0 for d in dos), "Metric")
    metric = [d*(2*j+1) for d in dos for j in range(n)]
    lower = [[0]*size for _ in metric]
    upper = [[0]*size for _ in metric]
    for i, lag in enumerate(rows):
        # The zero transfer cancels from the base diagonal.
        neg_lo = neg_hi = 0
        for j in range(n):
            r = i*n+j
            if j:
                neg_lo += 2*lag[j][0]
                neg_hi += 2*lag[j][1]
            factor = 100-pct if j else 100+pct
            lower[r][r] = (lag[2*j+1][0]-neg_hi)*factor//100
            upper[r][r] = up((lag[2*j+1][1]-neg_lo)*factor, 100)
            for k in range(j):
                s = i*n+k
                x, y = lag[j-k], lag[j+k+1]
                lower[r][s] = lower[s][r] = (x[0]+y[0])*(100+pct)//100
                upper[r][s] = upper[s][r] = up((x[1]+y[1])*(100+pct), 100)
    for (i, j), lag in pair_lags.items():
        for h in range(n):
            r = i*n+h
            t = j*n+h
            for k in range(n):
                s = i*n+k
                u = j*n+k
                x, y = lag[abs(h-k)], lag[h+k+1]
                lo, hi = x[0]+y[0], x[1]+y[1]
                lower[r][u] = lower[u][r] = lo
                upper[r][u] = upper[u][r] = hi
                lower[r][s] -= hi
                upper[r][s] -= lo
                lower[t][u] -= hi
                upper[t][u] -= lo
    return lower, upper, metric


def trial(a, g):
    """Untrusted heuristic. Only positive Python integers exit this function."""
    import numpy as np
    root = np.sqrt(g)
    mat = np.asarray(a, dtype=float)/float(Q)/root[:, None]/root[None, :]
    v = np.linalg.eigh(mat)[1][:, -1]
    return [max(1, int(abs(t)*2**78)) for t in v/root]


def dot(a, b):
    return sum(map(mul, a, b))


def rows_bound(a, x, gx):
    # A has nonnegative off-diagonals. The signed diagonal stays in the row.
    return max(F(dot(row, x), Q*v) for row, v in zip(a, gx, strict=True))


def majorant(low, high):
    return [[u if i == j else max(-l, u) for j, (l, u) in enumerate(zip(a, b, strict=True))]
            for i, (a, b) in enumerate(zip(low, high, strict=True))]


def verify_vector(x, g):
    require(len(x) == len(g) and all(type(v) is int and v > 0 for v in x), "Bad trial")
    return list(map(mul, x, g))


def eigen(low, high, g, propose=trial, *, deflation_divisor=1):
    """Rigorous even when the largest eigenvector or entries have mixed signs."""
    require(type(deflation_divisor) is int and deflation_divisor >= 1, "Bad deflation divisor")
    x = propose(high, g)
    gx = verify_vector(x, g)
    norm = dot(x, gx)
    ylo, yhi = [[dot(row, x) for row in matrix] for matrix in (low, high)]
    bottom = F(dot(x, ylo), Q*norm)
    ray_hi = F(dot(x, yhi), Q*norm)
    major = majorant(low, high)
    top = rows_bound(major, x, gx)
    if top-bottom > F(1, 10**10):
        # Signed comparisons can have strictly larger absolute majorants.
        # Deflate an exact rank-one form vanishing on the trial complement.
        for i in range(len(g)):
            for j in range(len(g)):
                shift = Q*gx[i]*gx[j]
                a = low[i][j]-up(shift, norm*deflation_divisor)
                b = high[i][j]-shift//(norm*deflation_divisor)
                major[i][j] = b if i == j else max(-a, b)
        z = propose(major, g)
        gz = verify_vector(z, g)
        complement = rows_bound(major, z, gz)
        if complement < ray_hi:
            # Use any scalar shift on the residual. Projecting onto the
            # orthogonal complement can only reduce the Euclidean norm.
            shift = (Q*bottom).__floor__()
            residual2 = sum(F(max(abs(l-shift*v), abs(u-shift*v))**2, d)
                            for l, u, v, d in zip(ylo, yhi, gx, g, strict=True))
            top = min(top, ray_hi+residual2/(Q*Q*norm*(ray_hi-complement)))
    require(bottom <= top, "Inconsistent enclosure")
    return bottom, top


def free(rows, dos):
    block = [eigen(*assemble([r], {}, [d])) for r, d in zip(rows, dos, strict=True)]
    return max(l for l, u in block), max(u for l, u in block)
