"""Decision-level value of preserving allocation information at fixed temperature."""
import sys, csv, itertools
from contextlib import contextmanager
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'validation'))
from compare import p, models, project, operators, prepare, tail, direct, check
from stress import relax
import numpy as np

@contextmanager
def thermal(t):
    check(t>0,'temperature')
    previous=p.KT
    try:
        p.KT=t*0.08617333262145
        yield
    finally:
        p.KT=previous

def scalar(e,a,d,n,b):
    flow=prepare(e,a,d)
    rows=flow.sum(axis=2)
    z=e/(2*p.KT)
    h=z/np.sinh(z)
    s=b.copy()
    for i,j in itertools.combinations(range(len(d)),2):
        v=np.zeros(len(d))
        v[i],v[j]=1/np.sqrt(d[i]),-1/np.sqrt(d[j])
        w=p.allocate(h,np.minimum(rows[:,i],rows[:,j]),flow[:,i,j].sum())
        s-=np.kron(np.outer(v,v),np.diag((w@h)/(2*np.arange(n)+1)))
    return s

def scan(model,t,n,m,sensitive=False):
    name,e,raw,d=model
    d=d/d.sum()
    a=project(raw,d)
    with thermal(t):
        b,u,k=operators(e,a,d,n,m)
        s=scalar(e,a,d,n,b)
        p.close(k,direct(e,a,d,n))
        c=max((e/(2*np.pi*p.KT))**2 @ a.sum(axis=2))
        x,y=tail.tail_terms(c,n)
        lo,uh,sh,dh=map(p.top,[k,u,s,b])
        check(min(uh-lo,sh-uh,dh-sh)>=-1e-10,'failed head order')
        U,S,D=[tail.ceiling(h,x,y) for h in (uh,sh,dh)]
        r=dict(panel=name,T_K=t,N=n,slices=m,feasible=lo,head_U=uh,head_S=sh,head_D=dh,
               U=U,S=S,D=D,gain_D=int(U<1<=D),gain_S=int(U<1<=S),
               strict_D=int(U<1<=dh),strict_S=int(U<1<=sh))
        if sensitive:
            for frac in (5,10):
                _,v,_=relax(e,a,d,n,m,frac/100)
                check(v>=U-1.e-10,'relaxation')
                r['stress_'+str(frac)]=v
        return r

def record(file,rows,write):
    f=ROOT/file
    if write:
        with f.open('w',newline='') as out:
            w=csv.DictWriter(out,fieldnames=rows[0],lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
    with f.open() as fp:
        for x,y in zip(rows,csv.DictReader(fp),strict=True):
            check(x.keys()==y.keys() and x['panel']==y['panel'],'fields')
            for key in x:
                if key!='panel':
                    check(abs(x[key]-float(y[key]))<1.e-10,key)

def main(write):
    out=[]
    refined=[]
    for model in models():
        rows=[scan(model,t,64,1024) for t in [*range(10,151,5),300]]
        out+=rows
        for x in rows:
            if x['gain_D']:
                y=scan(model,x['T_K'],128,2048,True)
                check(y['feasible']>=x['feasible']-1.e-10,'variational lower bound')
                refined.append(y)
        print(model[0],[(x['T_K'],x['gain_S']) for x in rows if x['gain_D']],flush=True)
    record('scan.csv',out,write)
    record('refined.csv',refined,write)
    for data in [out,refined]:
        print(len(data),{k:sum(r[k] for r in data) for k in ['gain_D','gain_S','strict_D','strict_S']})
    print('U below 1 under 5/10 percent',[sum(r[k]<1 for r in refined) for k in ['stress_5','stress_10']])

if __name__=='__main__':
    main('--write' in sys.argv)
