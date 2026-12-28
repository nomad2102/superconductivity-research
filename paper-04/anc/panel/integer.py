"""Independent integer checks on the sealed, rounded finite coefficient arrays."""
import csv
import hashlib
import math

import numpy as np

from sources import HERE,SCALE,inputs
from forecast import load,pack_key


def exact_arrays(packed):
    n,m = (len(packed)-1)//2,packed.shape[1]
    i,a = np.divmod(np.arange(n*m),m)
    near = packed[abs(i[:,None]-i),a[:,None],a]
    far = packed[i[:,None]+i+1,a[:,None],a]
    A = near.astype(object)+far.astype(object)-packed[-1,a[:,None],a].astype(object)
    B = near.astype(object)-far.astype(object)
    d = (2*i+1).astype(object)
    assert B.min()>=0 and all(isinstance(t,int) for t in (A[0,0],B[0,0],d[0]))
    return A,B,d


def exact_gain(A,B,d,v):
    """Clear every positive denominator of every clipped comparison."""
    v = np.array(v,dtype=object)
    if v.min()<=0:
        return False
    common = math.lcm(*d.tolist())
    num = abs(A)*v*d[:,None]-B*v[:,None]*d
    parts = np.maximum(num,0)*(common//d)
    return bool(np.all(parts.sum(axis=1)<SCALE*common*v*d))


def exact_signed(A,B,d,w):
    """An integer congruence gives a sufficient SPD check for sym(W M)."""
    w = w.astype(object)
    D = SCALE*d+B.sum(axis=1)
    if (w*(D+SCALE*d)-w@B).min()<0:
        return False,None
    Q = 2*np.diag(w*D)-w[:,None]*A-A.T*w
    assert np.array_equal(Q,Q.T) and isinstance(Q[0,0],int)
    # Floating point is used only to propose an integer matrix.
    try:
        R0 = np.linalg.inv(np.linalg.cholesky(Q.astype(float)).T)
    except np.linalg.LinAlgError:
        return False,None
    R = np.rint(1e8*R0/abs(R0).max()).astype(np.int64).astype(object)
    if np.any(np.tril(R,-1)!=0) or np.any(np.diag(R)==0):
        return False,None
    Y = (R.T@Q)@R
    valid = (2*np.diag(Y)-abs(Y).sum(axis=1)).min()>0
    assert isinstance(Y[0,0],int) and np.array_equal(Y,Y.T)
    return bool(valid),R.astype(np.int64)


def run():
    models = {s.name:s for s in inputs()}
    data = np.load(HERE/"coefficients.npz")
    results,proposals = [],{}
    for row in load():
        label,T,n = row["label"],row["T"],row["N"]
        key = pack_key(label,T,n)
        A,B,d = exact_arrays(data[key])
        w = np.tile(models[label].dos,n)
        gain_ok = exact_gain(A,B,d,row["witness"])
        basic_ok,R = exact_signed(A,B,d,w)
        if R is not None:
            proposals[key] = R.astype(np.int32)
        results.append(dict(label=label,T_K=T,N=n,dynamic=gain_ok,signed_basic=basic_ok,
                         dynamic_agrees=gain_ok==(row["dynamic"]<1),
                         basic_agrees=basic_ok==row["basic"],
                         residual_supported=(not row["signed"]["excluded"] or basic_ok or gain_ok)))
        if n==64 and T==128:
            print("Checked integer comparisons",label,flush=True)
    with (HERE/"integer.csv").open("w",newline="") as fp:
        writer = csv.DictWriter(fp,fieldnames=results[0],lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    np.savez_compressed(HERE/"congruences.npz",**proposals)


if __name__=="__main__":
    run()
