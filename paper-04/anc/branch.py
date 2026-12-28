"""Rational enclosure of local branch data at the singular coupling."""
from interval import Q, kernel, dot, require, n, I

def linear(*terms):
    return tuple(sum(x[i] for x in terms) for i in (0,1))

def product(*terms):
    a,b=Q(1),Q(1)
    for c,d in terms:
        v=a*c,a*d,b*c,b*d
        a,b=min(v),max(v)
    return a,b

def minus(x):
    return (-x[1],-x[0])

def attain(l,r):
    a,b=kernel(l),kernel(r)
    # Candidate null vectors with zeroth entry fixed at one.
    X=[Q(k,10**8) for k in (10**8,26580026,10282458,3747359,764129,-667206,-1360893,-1686253)]
    Z=[Q(k,10**8) for k in (10**8,27258666,19235194,10923623,6697892,4335494,2929936,2044028)]
    R=[Q(k,100) for k in [100,38,15,6,3,3,3,3]]
    P=[Q(k,100) for k in [100,34,24,14,9,6,4,3]]
    tail=range(1,n)
    def enclose(x,w,transpose):
        eps=Q(1,10**6)
        require(x[0]==w[0]==1 and min(w)>0,'vectors')
        for A,B,D,M in [a,b]:
            if transpose:
                A=list(zip(*A))
                M=list(zip(*M))
            for i in tail:
                slack=D[i]*w[i]-sum(abs(A[i][j])*w[j] for j in tail)
                require(abs(dot(M[i],x)) < eps*slack,('slack',i,transpose))
        return [(Q(1),Q(1))]+[(x[i]-eps*w[i],x[i]+eps*w[i]) for i in tail]
    x=enclose(X,R,False)
    z=enclose(Z,P,True)
    require(all(x[i][0]>0 for i in range(5)) and all(x[i][1]<0 for i in range(5,n)),'sign change')
    M1=kernel(Q(1))[3]
    M0=kernel(Q(0))[3]
    slope=linear(*(product(z[i],(M1[i][j]-M0[i][j],)*2,x[j]) for i in I for j in I))
    def coefficient(i):
        main=product((a[2][i],b[2][i]),x[i],x[i])
        other=linear(*(product((a[1][i][j],b[1][i][j]),x[j],x[j]) for j in I))
        return product(z[i],x[i],linear(main,minus(other)),(Q(1,2),)*2)
    beta=linear(*(coefficient(i) for i in I))
    require(Q('-1.91490')<slope[0]<=slope[1]<Q('-1.91488'),'slope')
    require(Q('.91270')<beta[0]<=beta[1]<Q('.91271'),'cubic')
    require(Q('1.44846')**2 < -slope[1]/beta[1] <= -slope[0]/beta[0] < Q('1.44847')**2,'amplitude')
    return slope,beta

if __name__=='__main__':
    for title,interval in zip(('slope','cubic'),attain(Q('1.1562336601'),Q('1.1562336602'))):
        print(title,*(float(t) for t in interval))
    print('Amplitude 1.44846 < C < 1.44847. Signs +++++---.')
