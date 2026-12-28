"""Retrospective comparison on selected short-window blocks, after unblinding."""
import csv
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent


def matrices(L, C):
    """Flatten in frequency-major order."""
    n, m = len(L)//2, len(C)
    if L.shape != (2*n,m,m) or C.shape != (m,m):
        raise ValueError("bad kernel shapes")
    j = np.arange(n)
    near = L[abs(j[:,None]-j)]
    far = L[j[:,None]+j+1]
    def square(t):
        return t.transpose(0,2,1,3).reshape(n*m,n*m)
    return square(near+far-C), square(near-far), np.repeat(2*j+1, m)


def signed(A, B, d, w):
    """Report measured reciprocity and several distinct signed comparisons."""
    if A.shape != B.shape or A.shape != (len(d),)*2 or d.shape != w.shape:
        raise ValueError("bad operator dimensions")
    if not all(np.isfinite(t).all() for t in (A,B,d,w)):
        raise ValueError("nonfinite coefficients")
    if B.min() < 0 or d.min() <= 0 or w.min() <= 0:
        raise ValueError("positivity")
    X, H = w[:,None]*A, w[:,None]*B
    S = (X + X.T)/2
    def defect(t):
        return float(np.linalg.norm(t-t.T)/np.linalg.norm(t)) if t.any() else 0.
    def score(D):
        return float(np.linalg.eigvalsh(S/np.sqrt(np.outer(D,D)))[-1])
    diagonal = d+B.sum(axis=1)
    eigenvalues = np.linalg.eigvals(A/diagonal[:,None])
    safe = score(w*d+np.minimum(H,H.T).sum(axis=1))
    balance = float(((2*w*d+H.sum(axis=1)-H.sum(axis=0))/(w*d)).min())
    full = score(w*diagonal)
    return dict(negative_fraction=float((A < 0).mean()), weighted_A_defect=defect(X),
                weighted_B_defect=defect(H), linear_abscissa=float(eigenvalues.real.max()),
                linear_radius=float(np.abs(eigenvalues).max()), reciprocal_minimum=safe,
                imbalance_slack=balance, full_score=full,
                excluded=safe < 1 or (balance >= 0 and full < 1))


def cases():
    sys.path.insert(0,str(HERE.parent / "mgb2-grids"))
    import mesh
    for tag, ids in (("k12q4",(1,)), ("k16q4",(1,4,5))):
        m = mesh.read(tag)
        saved = json.loads((mesh.PRED/(tag+".json")).read_text())
        mesh.require(mesh.predict(m) == saved, "changed inputs")
        for block in ids:
            s = m.blocks[block]
            A, B, d = matrices(*mesh.lag_for(m,s))
            # Global factors cancel. The trial weights are suggested by
            # quadrature, with no assumption that they enforce reciprocity.
            w = np.tile(m.mult[m.ik[s]]*np.exp(-(m.energy[s]/.1)**2),mesh.N)
            yield dict(label=tag, block=block, states=len(s), **signed(A,B,d,w))


if __name__ == "__main__":
    for i,row in enumerate(cases()):
        if i == 0:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()
