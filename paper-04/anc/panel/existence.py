"""Fixed-point witnesses for the complementary nonzero cases. Integer verification."""
import csv
import json
from math import isqrt
import numpy as np
from robust import ROOT, SCALE as S, require, read_checked

P = 10**15


def matrices(packed):
    m = packed.shape[1]
    n = (len(packed)-1)//2
    require(packed.dtype.kind=='i' and packed.shape==(2*n+1,m,m),'packed dimensions')
    p = packed.astype(object)
    i,a = np.divmod(np.arange(m*n),m)
    left = p[abs(i[:,None]-i),a[:,None],a]
    right = p[i[:,None]+i+1,a[:,None],a]
    A = left+right-p[-1,a[:,None],a]
    B = left-right
    d = (2*i+1).astype(object)
    require(B.min()>=0 and type(A[0,0]) is int,'kernel')
    return A,B,d


def generate(packed,gap,T):
    # Floating point proposes a center and a preconditioner. Neither is trusted.
    a,b,d = matrices(packed)
    a,b,d = a.astype(float)/S,b.astype(float)/S,d.astype(float)
    g = gap.reshape(packed.shape[1],-1).T.ravel()
    c = g/(d*T*np.pi*1.380649e-23/1.602176634e-22)
    for _ in range(12):
        t = 1/np.hypot(1,c)
        z = d+b@t
        f = c*z-a@(c*t)
        j = np.diag(z)-(a+c[:,None]*b*c)*t**3
        if max(abs(f))<2e-13:
            break
        c -= np.linalg.solve(j,f)
    R = np.linalg.inv(j)
    require(max(np.max(abs(c)),np.max(abs(R)))*P<2**63,'witness representation')
    return np.rint(P*c).astype(np.int64),np.rint(P*R).astype(np.int64)


def certify(packed,x,y,units):
    A,B,d = matrices(packed)
    m = len(d)
    require(x.dtype.kind==y.dtype.kind=='i' and x.shape==(m,) and y.shape==(m,m),'witness')
    require(type(units) is int and units>=0 and B.min()>=2*units,'interval')
    X,Y = x.astype(object),y.astype(object)
    T = np.array([isqrt(P**4//(P**2+t*t)) for t in X],dtype=object)
    den = P**2+X*X
    require(np.all(T**2*den<=P**4) and np.all((T+1)**2*den>P**4),'sqrt bracket')
    V = abs(X)
    am,bm = abs(A).sum(axis=1),B.sum(axis=1)
    Z = S*P*d+B@T
    # f(X/P) lies in (F +/- e)/(S P^2).
    F = X*Z-A@(X*T)
    e = V*bm+abs(A)@V+units*m*(2*V+3*P)*P
    H = abs(Y@F)+abs(Y)@e
    # K/P approximates the Jacobian. E bounds its row errors in units 1/(S P^3).
    K = (np.diag(Z*P**4)-(A*P**2+X[:,None]*B*X)*(T**3))//(S*P**4)
    E = bm*P**2+3*(V*(B@V)+am*P**2)+m*S*P**2+units*m*(5*P+2*V)*P**2
    G = abs(np.diag(np.full(m,P**2,dtype=object))-Y@K).sum(axis=1)
    Q = G*S*P**2+abs(Y)@E
    # Lipschitz bounds for the Jacobian, scaled by S P.
    L = (2*P+3*V)*(bm+2*m*units)+3*P*(am+3*m*units)
    U = abs(Y)@L
    require(all(type(t) is int and t>=0 for v in (H,Q,U) for t in v),'integer budgets')
    for power in range(14,1,-1):
        D = 10**power
        lhs = max(D**2*H*P+D*Q+U*P**2)
        rhs = D*S*P**4
        if max(V)*D>P and lhs<rhs:
            return D,int(lhs),rhs
    return None


def run(create=False,extra=False):
    base = 'existence-extra' if extra else 'existence'
    if extra:
        coeff = ROOT/'extension-inputs.npz'
        starts = ROOT/'sensitivity.npz'
        if create:
            from sources import inputs
            models = {s.name:s for s in inputs()}
            p = {}
            for label,T,n in [('AlV3',2,128)]:
                lag,c = models[label].kernel(T,n)
                p[f'{label}_{T}_{n}'] = np.concatenate([lag,c[None]])
            np.savez_compressed(coeff,**p)
    else:
        doc = json.loads(read_checked('forecasts.json',(ROOT/'seal.sha256').read_text().split()[0]))
        read_checked('coefficients.npz',doc['coefficients'])
        coeff = ROOT/'coefficients.npz'
        starts = ROOT/'solutions.npz'
    data = np.load(coeff,allow_pickle=False)
    if extra:
        keys = sorted(data.files)
        require(keys==['AlV3_2_128'],'unexpected extension inputs')
        with np.load(ROOT/'coefficients.npz',allow_pickle=False) as old:
            part = data[keys[0]]
            basecase = old['AlV3_2_64']
            require(np.array_equal(part[:128],basecase[:-1]) and
                    np.array_equal(part[-1],basecase[-1]),'extension prefix')
    else:
        exclusions = np.load(ROOT/'congruences.npz',allow_pickle=False)
        keys = sorted(set(data.files)-set(exclusions.files))
        require(len(data.files)==210 and len(keys)==100,'coverage')
    path = ROOT/(base+'.npz')
    if create:
        proposed = {}
        with np.load(starts,allow_pickle=False) as solutions:
            for key in keys:
                T = int(key.split('_')[-2])
                X,Y = generate(data[key],solutions[key+'_1'][0],T)
                proposed[key+'_x'],proposed[key+'_y'] = X,Y
        np.savez_compressed(path,**proposed)
    rows = []
    with np.load(path,allow_pickle=False) as proof:
        for key in keys:
            x,y = proof[key+'_x'],proof[key+'_y']
            label,T,n = key.rsplit('_',2)
            b = 3 if label.startswith('CaC6-') else 1
            require(data[key].shape==(2*int(n)+1,b,b),'dimension mismatch '+key)
            outcome = None
            for units in (1,0):
                outcome = certify(data[key],x,y,units)
                if outcome:
                    break
            require(outcome is not None,'no contraction '+key)
            D,left,right = outcome
            rows.append(dict(label=label,T_K=T,N=n,coefficient_units=units,
                 radius_inverse=D,center_max_scaled=max(abs(int(a)) for a in x),left=left,right=right))
            if len(rows)%20==0:
                print('Checked',len(rows),flush=True)
    output = ROOT/(base+'.csv')
    data.close()
    if create:
        with output.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
    else:
        with output.open() as f:
            require(list(csv.DictReader(f))==[{k:str(v) for k,v in r.items()} for r in rows],'table drift')
    print(base,len(rows),'minimum units',min(r['coefficient_units'] for r in rows),
          'largest radius',1/min(r['radius_inverse'] for r in rows),flush=True)


if __name__=='__main__':
    import sys
    run('--create' in sys.argv,'--extra' in sys.argv)
