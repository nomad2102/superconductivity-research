"""Portable integer sensitivity check on the stored finite gap exclusions.

Run in the data directory with NumPy. No original solver or spectrum needed.
Radii count 10**-12 absolute units per entry in the packed L and C tables.
"""
import csv
import hashlib
import json
from math import lcm
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
SCALE = 10**12


def require(ok, text):
    if not ok:
        raise ValueError(text)


def read_checked(name, expected):
    blob = (ROOT/name).read_bytes()
    require(hashlib.sha256(blob).hexdigest()==expected,name)
    return blob


def entries(packed,n):
    """Generate real-system matrices in integer units, frequency major."""
    b = packed.shape[1]
    require(packed.dtype.kind=='i' and packed.shape==(2*n+1,b,b),'coefficient layout')
    L = packed[:-1].astype(object)
    C = packed[-1].astype(object)
    A = np.block([[L[abs(i-j)] + L[i+j+1] - C for j in range(n)] for i in range(n)])
    B = np.block([[L[abs(i-j)] - L[i+j+1] for j in range(n)] for i in range(n)])
    d = np.repeat(np.array([2*i+1 for i in range(n)],dtype=object),b)
    require(isinstance(A[0,0],int) and isinstance(B[0,0],int) and B.min()>=0,'coefficient sign')
    return A,B,d


def signed(A,B,d,w,proposal):
    m = len(d)
    require(proposal.dtype.kind=='i' and proposal.shape==(m,m),'integer witness')
    R = proposal.astype(object)
    require(not np.tril(R,-1).any() and all(np.diag(R)!=0),'triangular witness')
    require(w.shape==d.shape and min(w)>0 and all(type(x) is int for x in w),'weights')
    D = SCALE*d+B.sum(axis=1)
    slack = w*D - B.T@w
    balance_steps = min(slack//(2*(m*w+sum(w))))
    V = np.diag(w*D)-w[:,None]*A
    Y = R.T@((V+V.T)@R)
    require(np.array_equal(Y,Y.T) and isinstance(Y[0,0],int),'congruence')
    margin = np.diag(Y) - (abs(Y).sum(axis=1)-abs(np.diag(Y)))
    # Absolute perturbation matrix applied to the all-ones vector after congruence.
    u = abs(R).sum(axis=1)
    loss = abs(R).T@(4*m*w*u+3*(w*sum(u)+sum(w*u)))
    require(min(loss)>0,'zero row budget')
    strict_steps = min((margin-1)//loss)
    return min(int(B.min())//2,balance_steps,strict_steps)


def weighted(A,B,d,weights):
    require(all(type(t) is int and t>0 for t in weights) and len(weights)==len(d),'gain weights')
    v = np.array(weights,dtype=object)
    L = lcm(*d.tolist())
    x = np.outer(d,v)
    y = np.outer(v,d)
    slack = SCALE*L*v*d - np.maximum(abs(A)*x-B*y,0)@(L//d)
    loss = (3*x+2*y)@(L//d)
    return min(int(B.min())//2,min((slack-1)//loss))


def verify():
    seal = (ROOT/'seal.sha256').read_text().split()[0]
    doc = json.loads(read_checked('forecasts.json',seal))
    read_checked('coefficients.npz',doc['coefficients'])
    rows = []
    expected = set()
    with np.load(ROOT/'coefficients.npz',allow_pickle=False) as data, \
         np.load(ROOT/'congruences.npz',allow_pickle=False) as proofs:
        for item in doc['forecasts']:
            label,t,n = item['label'],item['T'],item['N']
            key = f'{label}_{t}_{n}'
            require(key in data.files and key not in expected,'key '+key)
            expected.add(key)
            has_signed = key in proofs.files
            has_weighted = item['dynamic']<1
            require(has_signed==item['basic']==item['signed']['excluded'],'comparison '+key)
            if not (has_signed or has_weighted):
                continue
            A,B,d = entries(data[key],n)
            w = np.array(([412,104,249] if label.startswith('CaC6-') else [1])*n,dtype=object)
            sr = signed(A,B,d,w,proofs[key]) if has_signed else None
            wr = weighted(A,B,d,item['witness']) if has_weighted else None
            require(all(x>=1 for x in (sr,wr) if x is not None),'insufficient error budget '+key)
            rows.append(dict(label=label,T_K=t,N=n,signed_units=sr,weighted_units=wr))
        require(expected==set(data.files) and set(proofs.files)<=expected,'input coverage')
    return rows


if __name__=='__main__':
    rows = verify()
    with (ROOT/'robust.csv').open('w',newline='') as output:
        writer = csv.DictWriter(output,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    for key in ['signed_units','weighted_units']:
        valid = [r for r in rows if r[key] is not None]
        print(key,len(valid),'minimum',min(valid,key=lambda r:r[key]))
