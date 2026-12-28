"""Weighted nonlinear zero-gap exclusion test for an isolated real block.

Only apply to the restricted, positive-frequency equations in README.md.
Caller checks block closure for the pairing and normal kernels, including C.
The result uses ordinary double precision, not directed interval arithmetic.
"""
from operator import index

import numpy as np


def _rows(lag, C, v):
    """Compute G_p(v) and D_p, without storing the square frequency matrix."""
    n, m = v.shape
    j = np.arange(n)
    d = 2 * j + 1
    G = np.empty_like(v)
    D = np.empty_like(v)
    # Soft cap of 8 MiB per n × chunk × m temporary for typical grids.
    chunk = max(1, (1 << 20) // (m * n))
    weighted = (v / d[:, None])[:, None, :]
    for i in range(n):
        for start in range(0, m, chunk):
            s = slice(start, start + chunk)
            near = lag[abs(i - j), s]
            far = lag[i + j + 1, s]
            normal = (near - far) / d[i]
            pair = near + far
            pair -= C[s]
            np.abs(pair, out=pair)
            pair *= weighted
            pair /= v[i, s][None, :, None]
            pair -= normal
            np.maximum(pair, 0., out=pair)
            G[i, s] = pair.sum(axis=(0, 2))
            D[i, s] = normal.sum(axis=(0, 2))
    return G, D


def gain(lag, C, v=None, steps=0, details=False):
    """Return a sufficient upper test value. Values < 1 force a zero block.

    lag[0:2*N,a,b] and C[a,b] already include quadrature weights. The
    comparison weights v broadcast to (N,m), defaulting to ones. Each of
    'steps' extra passes adjusts all N*m weights. With details=True return
    (smallest recomputed value, its weights, list of all values tried).
    """
    if any(np.iscomplexobj(arg) for arg in (lag, C, v)):
        raise ValueError("only real comparison data are supported")
    lag = np.asarray(lag, dtype=float)
    C = np.asarray(C, dtype=float)
    steps = index(steps)
    if lag.ndim != 3 or not lag.size or len(lag) % 2 or steps < 0:
        raise ValueError("expected 2N nonempty lag matrices and nonnegative steps")
    n, m = len(lag) // 2, lag.shape[1]
    if C.shape != (m, m) or lag.shape[1:] != C.shape or not np.isfinite(C).all():
        raise ValueError("expected finite C matching the square lag matrices")
    if not np.isfinite(lag[0]).all() or lag[-1].min() < 0 or any(
            not (a >= b).all() for a, b in zip(lag, lag[1:])):
        raise ValueError("lag must be finite, nonnegative and nonincreasing")
    v = np.array(np.broadcast_to(1. if v is None else v, (n, m)), dtype=float)
    if not np.isfinite(v).all() or v.min() <= 0.:
        raise ValueError("comparison weights must be finite and strictly positive")
    best = np.inf
    history = []
    with np.errstate(over="raise", divide="raise", invalid="raise"):
        for k in range(steps + 1):
            rows, D = _rows(lag, C, v)
            theta = float(rows.max())
            if not np.isfinite(theta):
                raise ArithmeticError("nonfinite bound")
            history.append(theta)
            if theta < best:
                best, witness = theta, v.copy()
            if theta == 0. or k == steps:
                break
            # A damped step keeps v positive even when an entire row is zero.
            factor = (rows + D) / (theta + D)
            v *= np.maximum(factor, 0.01)
            if v.min() <= 0.:
                raise ArithmeticError("weight underflow")
    return (best, witness, history) if details else best
