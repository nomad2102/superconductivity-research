"""Check the stronger balance and raw quadratic hypotheses of the finite Lean theorem."""
import csv
import numpy as np
from sources import HERE,SCALE,inputs
from forecast import load,pack_key
from integer import exact_arrays


def check_case(packed,weights,proposal):
    A,B,d = exact_arrays(packed)
    w = np.array([int(t) for t in weights],dtype=object)
    if not np.array_equal(w,weights) or min(w)<=0:
        raise ValueError('nonintegral or nonpositive weights')
    D = SCALE*d+B.sum(axis=1)
    balance = w*D-w@B
    Q = 2*np.diag(w*D)-w[:,None]*A-A.T*w
    R = proposal.astype(object)
    if not np.array_equal(Q,Q.T) or not all(isinstance(x,int) for x in (R[0,0],Q[0,0],balance[0])):
        raise ValueError('integer matrices required')
    if R.shape!=Q.shape or np.any(np.tril(R,-1)) or not np.all(np.diag(R)!=0):
        raise ValueError('invertibility certificate')
    Y = (R.T@Q)@R
    if not np.array_equal(Y,Y.T):
        raise ValueError('congruence not symmetric')
    margin = 2*np.diag(Y)-abs(Y).sum(axis=1)
    return int(min(balance)),int(min(margin))


def verify():
    models = {s.name:s for s in inputs()}
    data = np.load(HERE/'coefficients.npz')
    witnesses = np.load(HERE/'congruences.npz')
    with (HERE/'results.csv').open() as f:
        observed = {(r['label'],int(r['T_K']),int(r['N'])):r['state'] for r in csv.DictReader(f)}
    rows = []
    for case in load():
        label,T,n = case['label'],case['T'],case['N']
        key = pack_key(label,T,n)
        if key not in witnesses.files:
            continue
        balance,margin = check_case(data[key],np.tile(models[label].dos,n),witnesses[key])
        rows.append(dict(label=label,T_K=T,N=n,dimension=len(witnesses[key]),
            balance_min=balance,dominance_min=margin,meets_hypotheses=balance>=0 and margin>0,
            comparison=observed[label,T,n]))
    if len(rows)!=len(witnesses.files) or not rows:
        raise ValueError('missing case')
    return rows


if __name__=='__main__':
    rows = verify()
    with (HERE/'bridge.csv').open('w',newline='') as f:
        w = csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
    print(len(rows),sum(r['meets_hypotheses'] for r in rows),set(r['comparison'] for r in rows))
    print('smallest integer margins',min(r['balance_min'] for r in rows),min(r['dominance_min'] for r in rows))
