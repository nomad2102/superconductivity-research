"""Post hoc row-amplitude and interband-total sensitivity at fixed support and DOS."""
import itertools
import sys
import numpy as np
from compare import p, prepare, floor, project, models, tail, check, save, operators, direct


def relax(e,a,d,n,m,delta):
    check(0<=delta<1,'fraction')
    low,high=1-delta,1+delta
    flow=prepare(e,a,d)
    rows=flow.sum(axis=2)
    trans=p.transfers(e,n)
    upper=np.zeros((n*len(d),)*2)
    for i in range(len(d)):
        k=p.single((rows[:,i]/d[i]) @ trans)
        block=high*k
        j=np.diag_indices(n)
        block[j]=np.maximum(block[j],low*k[j])
        upper[i*n:(i+1)*n,i*n:(i+1)*n]=block
    free=p.top(upper)
    for i,j in itertools.combinations(range(len(d)),2):
        v=np.zeros(len(d))
        v[i],v[j]=1/np.sqrt(d[i]),-1/np.sqrt(d[j])
        ceiling=high*np.minimum(rows[:,i],rows[:,j])
        minimum=low*flow[:,i,j].sum()
        c=floor(e,ceiling,minimum,n,m)
        upper-=np.kron(np.outer(v,v),p.fold(c))
    C=high*max((e/(2*np.pi*p.KT))**2 @ a.sum(axis=2))
    mixed,rem=tail.tail_terms(C,n)
    return upper,tail.ceiling(p.top(upper),mixed,rem),free


def examples(n=64,m=2048):
    out=[]
    for name,e,raw,d in models():
        d=d/d.sum()
        a=project(raw,d)
        known=p.top(direct(e,a,d,n))
        ref=operators(e,a,d,n,m)[1]
        last=0.
        for delta in (0.,.05,.1):
            u,v,free=relax(e,a,d,n,m,delta)
            if not delta:
                p.close(u,ref)
            check(v>=last-1.e-10 and v>=(1+delta)*known-1.e-10,'admissible witness or nesting')
            out.append(dict(panel=name,delta=delta,known_scaled=(1+delta)*known,
                            D=free,head_upper=p.top(u),full_upper=v))
            last=v
    return out


if __name__=='__main__':
    rows=examples()
    save('stress.csv',rows,'--write' in sys.argv)
    for r in rows:
        if r['delta']:
            print(r['panel'],r['delta'],round(r['full_upper'],6))
