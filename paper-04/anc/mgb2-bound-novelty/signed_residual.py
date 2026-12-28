"""Frozen nonlinear comparison for closed real blocks, independent of gap output.

See signed.md. The inverse is used to propose weights and to report a margin.
A separate positive-definiteness check uses the original operator.
"""
import hashlib

import numpy as np

from signed import matrices


def enclosure(A, B, d):
    """Upper bound g on |gap| / frequency at every possible fixed point."""
    K = abs(A)
    x, t = np.ones_like(d, dtype=float), np.zeros_like(d, dtype=float)
    for _ in range(100):
        g = (K @ x)/(d + B @ t)
        t = 1/np.hypot(1., g)
        x = g*t
    lo = t/(d + B.sum(axis=1))
    hi = 1/(d + B @ t)
    T = abs((A*((lo+hi)/2)) @ A) + (K*((hi-lo)/2)) @ K
    for _ in range(20):
        g = np.minimum(g, np.minimum(T @ x, K @ x)/(d+B @ t))
        t = 1/np.hypot(1., g)
        x = g*t
    return g


def _matrix_test(A, B, d, w, g):
    """Evaluate three proposed vectors. Always test the direct form separately."""
    if not np.isfinite(g).all() or g.min() <= 0:
        return dict(excluded=False, reason="nonpositive or nonfinite enclosure")
    D = d+B.sum(axis=1)
    F = np.eye(len(d))-A/D[:,None]
    P = np.linalg.inv(F)*np.outer(g,g)
    W = w.copy()
    scores = []
    best = None
    for k, step in enumerate((.25,.275,0.)):
        slack = float(((W*(d+D) - W @ B)/(W*d)).min())
        z = np.sqrt(W*D)
        Q = z[:,None]*P/z
        eig, vec = np.linalg.eigh((Q+Q.T)/2)
        margin = float(1+eig[0])
        scores.append(dict(step=k,margin=margin,slack=slack))
        # The residual-square remainder needs W*D >= W@B. The reported
        # slack uses the basic comparison's convention, one unit higher.
        if slack>1.000001 and (best is None or margin>best[0]):
            best = (margin,k,W.copy())
        v = vec[:,0]
        gradient = v*(Q @ v-eig[0]*v)
        scale = abs(gradient).max()
        if scale > 0 and step:
            W *= np.exp(step*gradient/scale)
    out = dict(excluded=False, history=scores, gmax=float(g.max()))
    if best is None:
        return dict(**out,reason="imbalance")
    margin,k,W = best
    out.update(step=k,margin=margin,slack=scores[k]["slack"],
               witness_sha256=hashlib.sha256(np.asarray(W,dtype="<f8").tobytes()).hexdigest())
    if margin<=1e-6:
        return out
    # Direct form on u. Use the unscaled M = diag(D)-A and no inverse.
    M = np.diag(D)-A
    S = W[:,None]*M
    R = (np.sqrt(W/D)/g)[:,None]*M
    H = (S+S.T)/2 + R.T @ R
    if H.diagonal().min()<=0:
        return out
    root = np.sqrt(H.diagonal())
    H = H/np.outer(root,root)
    H = (H+H.T)/2
    try:
        factor = np.linalg.cholesky(H)
    except np.linalg.LinAlgError:
        return out
    err = np.linalg.norm(factor@factor.T-H,ord=np.inf)
    out.update(cholesky_error=float(err),min_pivot=float(factor.diagonal().min()),
               excluded=bool(err<1e-8 and factor.diagonal().min()>1e-6))
    return out


def certify(lag, C, w):
    """Return a report for one closed block, never reading any solution.

    Inputs are real (2N,m,m) lag matrices, the (m,m) Coulomb matrix and
    positive (m,) quadrature weights. All must refer to the same row order.
    """
    if any(np.iscomplexobj(v) for v in (lag,C,w)):
        raise ValueError("real inputs required")
    lag,C,w = (np.asarray(v,dtype=float) for v in (lag,C,w))
    if (lag.ndim != 3 or not lag.size or len(lag)%2 or w.shape != (len(C),)
        or not all(np.isfinite(v).all() for v in (lag,C,w))
        or lag.min()<0 or np.any(lag[1:]>lag[:-1]) or w.min()<=0):
        raise ValueError("invalid or nonmonotone inputs")
    A,B,d = matrices(lag,C)
    try:
        with np.errstate(over="raise",invalid="raise",divide="raise"):
            g = enclosure(A,B,d)
            return _matrix_test(A,B,d,np.tile(w,len(lag)//2),g)
    except (np.linalg.LinAlgError,FloatingPointError):
        return dict(excluded=False,reason="numerically indeterminate")
