"""Check a rational cover and lower witnesses. Standard Python 3.11+, no floats in decisions."""
from fractions import Fraction as F
import json
from pathlib import Path

S = 10**18
LO, HI = F('0.2308678'), F('0.2308680')
GLO, GHI = F('1.3181401'), F('1.3181403')


def require(ok, label):
    if not ok:
        raise ValueError(label)


def pi_bounds():
    # Machin's formula. Two adjacent alternating partial sums bracket arctan.
    def a(q,k):
        return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(k))
    return 16*a(5,12)-4*a(239,13),16*a(5,13)-4*a(239,12)


def ratio(x,j):
    if x is None:
        return 1,j*j
    p,q=x.numerator,x.denominator
    return p*q,p*p+(j*q)**2


def rayleigh(x,y):
    """Finite trial vector sqrt(p_n)*y_n, padded by zeros."""
    require(all(type(a) is int for a in y) and any(y),'invalid trial')
    n=len(y)
    energy=sum((2*i+1)*a*a for i,a in enumerate(y))
    value=F()
    for j in range(1,2*n):
        c=2*sum(y[i]*(y[i-j]-y[i]) for i in range(j,n))
        c+=sum(y[i]*y[j-1-i] for i in range(max(0,j-n),min(j,n)))
        value+=c*F(*ratio(x,j))
    return value/energy


def upper(x,w):
    """Check head weights w_i, flat w_N through infinity, via N+1 extended rows."""
    n=len(w)-1
    require(n>=1 and all(type(a) is int for a in w) and min(w)==w[n]>0,'bad weights')
    require(x is None or x>=0,'negative frequency')
    jmax=3*n
    lo,hi=[0],[0]
    for j in range(1,jmax+1):
        a,b=ratio(x,j)
        lo.append(a*S//b)
        hi.append((a*S+b-1)//b)
    # S times w_i/p_i rounded up. Only used with nonnegative multipliers.
    d=[(w[min(i,n)]*S+2*i)//(2*i+1) for i in range(n+jmax+1)]
    rem=F(2,3*(jmax-n)**2)*(1 if x is None else x)
    worst=F(-100)
    for i in range(n+1):
        plus=sum(hi[j]*(d[i+j]+d[i-j if j<=i else j-i-1]) for j in range(1,jmax+1))
        loss=F(2*sum(lo[:i+1]),(2*i+1)*S)
        bound=F(plus,S*S*w[i])-loss+rem*F(w[n],w[i])
        worst=max(worst,bound)
    return worst


def check(data):
    p,q=pi_bounds()
    points=[(F(x),w) for x,w in data['samples']]
    require(points and points[0][0]==0 and points[-1][0]==16,'incomplete domain')
    prev=None
    peak=F(0)
    for x,w in points:
        value=upper(x,w)
        if prev is not None:
            y,u=prev
            require(y<x,'nodes must increase')
            cap=max(u,value)+F(9,2)*(x-y)**2
            require(cap<HI*p,f'unresolved interval {y} to {x}')
            peak=max(peak,cap)
        prev=x,value
    require(F(1,2)<HI*p,'outer interval')
    v=rayleigh(F('1.20557'),data['area_trial'])
    require(v>LO*q,'lower witness')
    g=rayleigh(None,data['gamma_trial'])
    t=upper(None,data['gamma_upper'])
    require(GLO<g<=t<GHI,'gamma enclosure')
    require((2*q*F('0.1827262'))**2<GLO and GHI<(2*p*F('0.1827263'))**2,'moment conversion')
    print('Verified intervals',len(points)-1,'largest N',max(len(w)-1 for _,w in points))
    print('Area enclosure (display approximations only)',float(v/q),float(peak/p))
    print('Gamma enclosure (display approximations only)',float(g),float(t))


if __name__=='__main__':
    check(json.loads(Path(__file__).with_name('witnesses.json').read_text()))
