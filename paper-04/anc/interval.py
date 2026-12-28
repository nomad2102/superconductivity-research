"""Exact finite cutoff example. Standard Python, rational arithmetic throughout."""
from fractions import Fraction as Q
from math import isqrt
from itertools import product

n = 8
I = range(n)
d = [2*i+1 for i in I]
S = 10**7
v = [100000000,26624049,10354513,3837277,863548,1007000,1480000,1700000]
q = [70205,18690,7271,2707,641,0,0,0]


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def kernel(lam):
    def L(k):
        return 4*lam/(4+k*k)
    A = [[L(i-j)+L(i+j+1)-(Q(2,5) if j<2 else 0) for j in I] for i in I]
    B = [[L(i-j)-L(i+j+1) for j in I] for i in I]
    D = [d[i]+sum(B[i]) for i in I]
    M = [[D[i]*(i==j)-A[i][j] for j in I] for i in I]
    require(all(B[i][j]==B[j][i]>=0 for i,j in product(I,I)),'balance')
    return A,B,D,M


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def positive(H):
    """Exact Schur complements in natural order. Return the pivots."""
    require(all(H[i][j]==H[j][i] for i,j in product(I,I)),'asymmetric')
    a = [row.copy() for row in H]
    for k in I:
        if a[k][k]<=0:
            return None
        for i in range(k+1,n):
            p = a[i][k]/a[k][k]
            for j in range(k+1,n):
                a[i][j] -= p*a[k][j]
    return [a[i][i] for i in I]


def sym(M):
    return [[(M[i][j]+M[j][i])/2 for j in I] for i in I]


def floor_sqrt(x):
    return isqrt((x*S*S).numerator//(x*S*S).denominator)


def upper(x):
    return Q(-((-x*S)//1),S)


def box(a,b,steps):
    A,B,_,_=a
    E=b[0]
    K=[[max(abs(A[i][j]),abs(E[i][j])) for j in I] for i in I]
    x,t=[1]*n,[0]*n
    for _ in range(steps):
        g=[upper(dot(K[i],x)/(d[i]+dot(B[i],t))) for i in I]
        t=[Q(floor_sqrt(1/(1+y*y)),S) for y in g]
        x=[Q(floor_sqrt(y*y/(1+y*y))+1,S) for y in g]
        require(all(0<g[i] and (1+g[i]**2)*t[i]**2<=1 and
                    (1+g[i]**2)*x[i]**2>=g[i]**2 for i in I),'bounds')
    return g


def interval(l,r,steps):
    """Lower tangent at the midpoint to the residual Gram matrix."""
    require(0<=l<r and steps>0,'interval')
    a,b = kernel(l),kernel(r)
    g = box(a,b,steps)
    W = [1/(b[2][k]*g[k]**2) for k in I]
    M0 = [[(a[3][i][j]+b[3][i][j])/2 for j in I] for i in I]
    pivots=[]
    for M in (a[3],b[3]):
        H = sym(M)
        for i,j in product(I,I):
            H[i][j] += sum(W[k]*(M0[k][i]*M[k][j]+M[k][i]*M0[k][j]
                               - M0[k][i]*M0[k][j]) for k in I)
        p=positive(H)
        require(p is not None,('tangent',l,r,steps))
        pivots.extend(p)
    return min(pivots)


def obstruction(l,r):
    """A negative quadratic direction for every positive diagonal weight."""
    require(all(z>=0 for z in q) and any(q),'nonnegative witness')
    vals=[-dot(row,q) for lam in [l,r] for i,row in enumerate(kernel(lam)[3]) if q[i]>0]
    require(min(vals)>0,('obstruction',l,r,min(vals)))
    return min(vals)


def two(l,r):
    """Lower bound the two-step comparator even at the zero solution."""
    require(0<=l<r and min(v)>0,'positive vector')
    U,V=kernel(l),kernel(r)
    def lower(i,j):
        a,b=0,0
        for k in I:
            products=[u[0][i][k]*w[0][k][j] for u in [U,V] for w in [U,V]]
            p,h = min(products),max(products)
            a+=min(p/U[2][k],p/V[2][k])
            b+=max(h/U[2][k],h/V[2][k])
        return max(a,-b,0)
    bound=min(sum(lower(i,j)*v[j] for j in I)/(v[i]*V[2][i]) for i in I)
    require(bound>1,('two',l,r,bound))
    return bound


def det(M):
    a=[row.copy() for row in M]
    z=Q(1)
    for k in I:
        p=next((i for i in range(k,n) if a[i][k]),None)
        if p is None:
            return Q(0)
        if p!=k:
            a[p],a[k]=a[k],a[p]
            z=-z
        z*=a[k][k]
        for i in range(k+1,n):
            h=a[i][k]/a[k][k]
            for j in range(k+1,n):
                a[i][j]-=h*a[k][j]
    return z


def coefficients(l,r):
    """Coefficients of det(M(l)+t M(r)) by row multilinearity."""
    M,N=kernel(l)[3],kernel(r)[3]
    coeff=[Q(0)]*(n+1)
    for bits in product((0,1),repeat=n):
        coeff[sum(bits)]+=det([(M,N)[bits[i]][i] for i in I])
    require(sum(coeff)==2**n*det(kernel((l+r)/2)[3]),'midpoint')
    return coeff


def pivot(l,r):
    """Check uniform bounds for every coupling in the threshold interval."""
    a,b = kernel(l),kernel(r)
    K = [[max(abs(a[0][i][j]),abs(b[0][i][j])) for j in I] for i in I]
    g = box(a,b,2)
    t = [Q(floor_sqrt(1/(1+y*y)),S) for y in g]
    require(1+g[0]**2<=8 and all((1+g[i]**2)*t[i]**2<=1 for i in I),'gamma')
    p = [Q(j,100) for j in [100,34,24,14,9,6,4,3]]
    h = [Q(j,100) for j in [100,38,15,6,3,3,3,3]]
    require(p[0]==h[0]==1 and min(p+h)>0,'normalization')
    m = min(a[2][j]*p[j]-sum(p[i]*K[i][j] for i in I) for j in range(1,n))
    z = min((d[i]+dot(a[1][i],t))*h[i]-dot(K[i],h) for i in range(1,n))
    col = [sum(p[i]*h[i]*b[1][i][j] for i in I) for j in I]
    cost = sum((p[j]*b[2][j]*h[j]+col[j])*h[j]**2 for j in range(1,n))
    margin = a[2][0]-col[0]-8*cost
    require(m>Q(85,1000) and z>Q(39,1000) and margin>Q(225,1000),'pivot')
    return m,z,margin


def skew():
    """An algebraic example that does not pass the one-coordinate test."""
    # D = 1.13, A = (D+alpha) I + b J, J is the skew rotation.
    D,alpha,b = Q('1.13'),Q('.003'),Q('.10')
    A=[[D+alpha,b],[-b,D+alpha]]
    B=[[Q('.10'),Q('.03')],[Q('.02'),Q('.11')]]
    require(all(1+sum(row)==D for row in B),'D')
    require(all(sum(col)<=D for col in zip(*B)),'balance')
    G=D+alpha+b
    j = (alpha**2+b**2)/(D*G**2)-alpha
    require(j>Q(28,10000) and all(A[i][i]>D for i in range(2)),'separation')
    return j


def main():
    a,b=Q('1.13'),Q('1.15624')
    require(all(positive(sym(kernel(x)[3])) for x in [Q(0),a]),'basic range')
    print('Pivot test lower margins',*(float(x) for x in pivot(a,b)))
    signs=coefficients(a,Q(2))
    require(signs[0]>0 and max(signs[1:])<0,'determinant coefficients')
    lo,hi=Q('1.1562336601'),Q('1.1562336602')
    require(a<lo<hi<b and det(kernel(lo)[3])>0>det(kernel(hi)[3]),'bracket')
    print('Root bracket',lo,hi)
    print('Determinant coefficients',*[float(c) for c in signs])
    edges=list(map(Q,['1.15','1.153','1.155','1.156','1.1562','1.15622']))
    for l,r,k in zip(edges,edges[1:],[2,3,6,12,32]):
        m=interval(l,r,k)
        print('Residual',float(l),float(r),k,'minimum pivot',float(m))
    l,r=edges[0],edges[-1]
    o=obstruction(l,r)
    c=min(two(l+(r-l)*Q(k,4),l+(r-l)*Q(k+1,4)) for k in range(4))
    require(o>98 and c>Q(1002,1000),'comparison margins')
    print('Minimum obstruction',float(o),'Two-step lower ratio',float(c))
    print('Two-coordinate example',float(skew()))
    print('All rational tests passed.')


if __name__=='__main__':
    main()
