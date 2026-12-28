"""Exact onset for further frequency grids and cutoff choices. Python 3.9+."""
from fractions import Fraction as Q
from math import isqrt
from independent import bareiss, check


def certify(n,left,right,lo,hi,cut=2):
    check(cut in [2,6] and cut<n, 'summation cutoff')
    ixs = range(n)
    tail = range(1,n)
    d = [2*i+1 for i in ixs]
    def matrices(lam):
        def phonon(k):
            return 4*lam/(4+k*k)
        A = [[phonon(i-j)+phonon(i+j+1)-(Q(2,5) if j<cut else 0) for j in ixs] for i in ixs]
        B = [[phonon(i-j)-phonon(i+j+1) for j in ixs] for i in ixs]
        check(all(B[i][j]==B[j][i]>=0 for i in ixs for j in ixs),'B')
        D = [d[i]+sum(B[i]) for i in ixs]
        M = [[D[i]*(i==j)-A[i][j] for j in ixs] for i in ixs]
        return A,B,D,M

    # Positive symmetric part up to left. Positive rational LDL pivots.
    for x in [Q(0),left]:
        M=matrices(x)[3]
        F=[[M[i][j]+M[j][i] for j in ixs] for i in ixs]
        for k in ixs:
            check(F[k][k]>0,'initial interval')
            for i in range(k+1,n):
                ratio=F[i][k]/F[k][k]
                for j in range(k+1,n):
                    F[i][j] -= ratio*F[k][j]

    # Two-sided uniform bounds in the single-coordinate criterion.
    a,b=matrices(left),matrices(right)
    K=[[max(abs(a[0][i][j]),abs(b[0][i][j])) for j in ixs] for i in ixs]
    mult=lambda R,x:[sum(y*z for y,z in zip(row,x)) for row in R]
    S=10**7
    def up(y):
        return Q(1+y*S//1,S)
    def downroot(y):
        return Q(isqrt((S*S*y)//1),S)
    x,t=[Q(1)]*n,[Q(0)]*n
    for _ in range(4):
        g=[up(v/(j+w)) for v,j,w in zip(mult(K,x),d,mult(a[1],t))]
        t=[downroot(1/(1+y*y)) for y in g]
        x=[downroot(y*y/(1+y*y))+Q(1,S) for y in g]
        check(all(t[i]*t[i]*(1+g[i]**2)<=1 and
                  x[i]*x[i]*(1+g[i]**2)>=g[i]**2 for i in ixs),'enclosure')

    def majorant(R,D):
        # Proposal only. Both strict inequalities are directly rechecked.
        w=[Q(1)]+[Q(0)]*(n-1)
        for _ in range(32):
            v=mult(R,w)
            w=[Q(1)]+[up((v[j]+Q(1,1000))/D[j]) for j in tail]
        u=mult(R,w)
        check(all(w[i]>0 and w[i]*D[i]>u[i] for i in tail),'tail majorant')
        return w
    p=majorant(list(zip(*K)),a[2])
    r=majorant(K,[j+w for j,w in zip(d,mult(a[1],t))])
    c=mult(zip(*b[1]),[u*v for u,v in zip(p,r)])
    cost=sum((p[j]*b[2][j]*r[j]+c[j])*r[j]**2 for j in tail)
    margin=a[2][0]-c[0]-(1+g[0]**2)*cost
    check(margin>1,'projection margin')
    print(n,'cutoff columns',cut,'projection margin',float(margin),flush=True)

    # Recover the degree-n polynomial by finite differences on 0..n.
    M,N = a[3],matrices(Q(2))[3]
    diff=[bareiss([[M[i][j]+k*N[i][j] for j in ixs] for i in ixs]) for k in range(n+1)]
    poly,base=[Q(0)]*(n+1),[Q(1)]
    for k in range(n+1):
        for j,tau in enumerate(base):
            poly[j]+=diff[0]*tau
        diff=[y-x for x,y in zip(diff,diff[1:])]
        base=[(u-k*v)/(k+1) for u,v in zip([Q(0)]+base,base+[Q(0)])]
    check(sum(poly)==bareiss([[M[i][j]+N[i][j] for j in ixs] for i in ixs]),'evaluation')
    check(poly[0]>0>poly[-1] and poly[-1]==bareiss(N),'end signs')
    index=next(k for k,tau in enumerate(poly) if tau<0)
    check(all(tau>0 for tau in poly[:index]) and max(poly[index:])<0,'variation')
    check(left<lo<hi<right and bareiss(matrices(lo)[3])>0>bareiss(matrices(hi)[3]),'bracket')
    print(n,'first negative power',index,'root endpoints',float(lo),float(hi),flush=True)


if __name__=='__main__':
    for n,l,r,a,b in [(4,'1','1.05','1.0405374','1.0405375'),
                      (16,'1.1','1.21','1.2036844','1.2036845'),
                      (32,'1.1','1.22','1.2170739','1.2170740')]:
        certify(n,Q(l),Q(r),Q(a),Q(b))
    for n,r,a,b in [(8,'1.21','1.2033300','1.2033301'),
                    (16,'1.26','1.2542634','1.2542635'),
                    (32,'1.27','1.2688128','1.2688129')]:
        certify(n,Q('1.15'),Q(r),Q(a),Q(b),6)
