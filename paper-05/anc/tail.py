"""A posteriori frequency-tail estimate for the zero-repulsion model."""
import argparse
import math
import numpy as np
import followup
import pilot as p


def row_constant(channels):
    second = [float(v @ (e/(2*math.pi*p.KT))**2) for e,v in channels]
    return max(sum(second[:2]),sum(second[2:]))


def tail_terms(C,n):
    if not (n>0 and math.isfinite(C) and C>=0):
        raise ValueError('Expected a positive section and a nonnegative moment')
    def s(k):
        return (1+1/k)/k
    a=C*max((s(n-i)+s(n+1+i))/(2*i+1) for i in range(n))
    b=2*C/(2*n+1)
    return math.sqrt(a*b),b/n


def ceiling(u,cross,d):
    return .5*(u+d+math.hypot(u-d,2*cross))


def run(name,channels,n):
    res=followup.run(name,channels,1,n)
    C=row_constant(channels)
    cross,d=tail_terms(C,n)
    u=res['upper']
    top=ceiling(u,cross,d)
    four=[v @ p.transfers(e,2*n) for e,v in channels]
    K=p.direct(four)
    lo=p.top(K)
    head=np.r_[0:n,2*n:3*n]
    tail=head+n
    finite_cross=float(np.linalg.norm(K[np.ix_(head,tail)],ord=2))
    finite_d=p.top(K[np.ix_(tail,tail)])
    p.close(p.top(K[np.ix_(head,head)]),res['original'])
    if max(finite_cross-cross,finite_d-d,lo-top,res['original']-lo)>p.TOL:
        raise ArithmeticError("Block or variational inequality failed")
    return dict(source=name,N=n,C=C,finite_upper=u,cross_upper=cross,tail_upper=d,
                full_upper=top,tail_increment=top-u,feasible_lower=lo,
                relative_gap=top/lo-1,finite_cross=finite_cross,finite_tail_top=finite_d)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    model=p.source()
    out=[]
    for name,kind in [('Golubov','normalized'),('Mitrovic','alternate')]:
        channels=model.channels(kind)
        for n in [16,32,64]:
            result=run(name,channels,n)
            out.append(result)
            print(name,n,result['feasible_lower'],result['full_upper'],result['tail_increment'],flush=True)
    p.save_or_check('tail.csv',out,ap.parse_args().write)


if __name__=='__main__':
    main()
