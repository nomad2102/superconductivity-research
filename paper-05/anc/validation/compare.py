"""Pointwise floors for reciprocal band spectra on discrete support."""
from pathlib import Path
import sys, csv, itertools, argparse
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
sys.path.insert(0,str(ROOT.parent/'bound-materials'))
import pilot as p
import tail
import sources
import numpy as np


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


def project(a,d,choice='mean'):
    """Preserve diagonal weights. Enforce detailed balance at every energy."""
    flows=a*d[None,:,None]
    if choice=='mean':
        flows=(flows+flows.transpose(0,2,1))/2
    elif choice in ('upper','lower'):
        for i,j in itertools.combinations(range(len(d)),2):
            flows[:,i,j]=flows[:,j,i]=flows[:,i,j] if choice=='upper' else flows[:,j,i]
    else:
        raise ValueError(choice)
    return flows/d[None,:,None]


def models():
    rows=np.genfromtxt(ROOT/'profiles.csv',names=True,delimiter=',',dtype=None,encoding='utf8')
    with (ROOT/'strengths.csv').open() as stream:
        for r in csv.DictReader(stream):
            name=r['panel']
            data=rows[rows['panel']==name]
            e=data['energy_meV']
            p.close(e,(np.arange(240)+.5)*.5)
            d=np.array([float(r['Ns']),float(r['Np'])])
            target=np.array([[float(r['ss']),float(r['sp'])],[float(r['ps']),float(r['pp'])]])
            check(abs((d[0]*target[0,1])/(d[1]*target[1,0])-1)<.04,'DOS mismatch')
            # The common interband profile is taken from the solid reverse curve.
            a=np.stack([data[c] for c in ('ss','ps','ps','pp')],axis=1).reshape(-1,2,2)
            raw=a*(2*np.gradient(e)/e)[:,None,None]
            a=raw*target/raw.sum(axis=0)
            yield name,e,a,d
    ca=next(sources.band_inputs())
    yield 'CaC6',ca.energy,ca.coupling,ca.dos.astype(float)


def prepare(e,a,d):
    check(e.ndim==d.ndim==1 and a.shape==(len(e),len(d),len(d)),'shape')
    check(all(np.all(np.isfinite(x)) for x in (e,a,d)) and np.all(a>=0) and
          min(e)>0 and min(d)>0 and np.all(np.diff(e)>0),'weights and energies')
    flow=a*d[None,:,None]
    check(np.max(abs(flow-flow.transpose(0,2,1)))<1e-12,'reciprocity')
    return flow


def floor(e,cap,total,n,m):
    """Left-constant lower estimate on each of m time intervals.
    Integrate the step function against cosines analytically.
    """
    check(m>=2*n and 0<=total<=cap.sum()+1e-12 and min(cap)>=0,'bad allocation')
    z=e/(2*p.KT)
    h=z/np.sinh(z)
    t=np.arange(m)/m
    out=[]
    for group in np.array_split(t,max(1,m//128)):
        costs=h*np.cosh(group[:,None]*z)
        order=costs.argsort(axis=1)
        c=cap[order]
        w=np.clip(total-np.cumsum(c,axis=1)+c,0,c)
        p.close(w.sum(axis=1),np.full(len(w),total))
        out.append(np.sum(w*np.take_along_axis(costs,order,axis=1),axis=1))
    # Integral on a slice = cos at center times sinc(k/2m) / m, including k=0.
    k=np.arange(2*n)
    return (np.concatenate(out) @ np.cos((1-t[:,None]-.5/m)*np.pi*k))*np.sinc(k/(2*m))/m


def direct(e,a,d,n):
    # Assemble from individual channels without using the penalty identity.
    c=np.einsum('ek,eij->ijk',p.transfers(e,n),a)
    return np.block([[np.sqrt(d[i]/d[j])*p.fold(c[i,j])
                      -(p.mass(c[i].sum(axis=0)) if i==j else 0)
                      for j in range(len(d))] for i in range(len(d))])


def operators(e,a,d,n,m):
    flow=prepare(e,a,d)
    nb=len(d)
    rows=flow.sum(axis=2)
    trans=p.transfers(e,n)
    base=np.zeros((nb*n,nb*n))
    for i in range(nb):
        s=slice(i*n,(i+1)*n)
        base[s,s]=p.single((rows[:,i]/d[i]) @ trans)
    known=base.copy()
    upper=base.copy()
    for i,j in itertools.combinations(range(nb),2):
        v=np.zeros(nb)
        v[i],v[j]=1/np.sqrt(d[i]),-1/np.sqrt(d[j])
        b=np.outer(v,v)
        x=flow[:,i,j]
        cap=np.minimum(rows[:,i],rows[:,j])
        f=floor(e,cap,x.sum(),n,m)
        known-=np.kron(b,p.fold(x @ trans))
        upper-=np.kron(b,p.fold(f))
    return base,upper,known


def assess(name,e,orig,d,n=64,m=2048,choice='mean'):
    d=d/d.sum()
    a=project(orig,d,choice)
    b,u,k=operators(e,a,d,n,m)
    # Compare a known assignment on the doubled basis with the all-index ceiling.
    full=direct(e,a,d,2*n)
    idx=np.concatenate([np.arange(n)+i*2*n for i in range(len(d))])
    jdx=idx+n
    p.close(full,full.T)
    p.close(k,full[np.ix_(idx,idx)])
    constant=max((e/(2*np.pi*p.KT))**2 @ a.sum(axis=2))
    mixed,rem=tail.tail_terms(constant,n)
    free,upper,known,lower=map(p.top,(b,u,k,full))
    ceiling=tail.ceiling(upper,mixed,rem)
    margin=min(-p.top(k-u),-p.top(u-b))
    check(min(margin,lower-known,ceiling-lower,
              rem-p.top(full[np.ix_(jdx,jdx)]),
              mixed-np.linalg.norm(full[np.ix_(idx,jdx)],2))>=-1e-10,'operator inequality')
    delta=np.abs(orig-a).sum()/orig.sum()
    return dict(panel=name,choice=choice,N=n,slices=m,D=free,known=known,head_upper=upper,
                reduction=1-upper/free,feasible=lower,upper=ceiling,excess=ceiling/lower-1,
                tail_addition=ceiling-upper,projection_L1=delta,order_margin=margin)


def calibration():
    data=np.genfromtxt(ROOT/'profiles.csv',names=True,delimiter=',',dtype=None,encoding='utf8')
    rows=[]
    for name,e,orig,d in models():
        if name=='CaC6':
            continue
        ys=data[data['panel']==name]
        for i,j,key in ((0,0,'ss'),(1,0,'ps'),(1,1,'pp')):
            raw=np.sum(2*np.gradient(e)*ys[key]/e)
            target=orig[:,i,j].sum()
            rows.append(dict(panel=name,channel=key,raw=raw,DOS_scaled=raw*d.sum(),target=target,
                             relative=raw*d.sum()/target-1))
    return rows


def save(name,rows,write=False):
    f=ROOT/name
    if write:
        with f.open('w',newline='') as fp:
            w=csv.DictWriter(fp,fieldnames=rows[0],lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
    with f.open() as fp:
        old=list(csv.DictReader(fp))
    for row,saved in zip(rows,old,strict=True):
        check(saved.keys()==row.keys(),'columns')
        for k,v in row.items():
            if isinstance(v,str):
                check(v==saved[k],'label')
            else:
                p.close(v,float(saved[k]))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    write=ap.parse_args().write
    save('calibration.csv',calibration(),write)
    rows=[]
    for case in models():
        res=assess(*case)
        print(res['panel'],*(round(res[k],7) for k in ('D','feasible','upper','reduction','excess')),flush=True)
        coarse=assess(*case,m=512)
        check(coarse['upper']>=res['upper']-1e-10,'nonmonotone lower step refinement')
        rows.extend([res,coarse])
        for opt in ('lower','upper'):
            rows.append(assess(*case,choice=opt))
    save('scores.csv',rows,write)

if __name__=='__main__':
    main()
