"""Second exact verification of the eight-frequency example, Python 3.9+.

Only the model and the short comparison witnesses are inputs. No data files
or other project modules are read. Display conversions to float occur only
after rational inequalities have been checked.
"""
from fractions import Fraction as F
from math import lcm


def check(truth, message):
    if not truth:
        raise ArithmeticError(message)


def bareiss(rows):
    """Integer determinant after clearing one denominator per row."""
    m = len(rows)
    numer, denom = [], 1
    for row in rows:
        scale = lcm(*(v.denominator for v in row))
        numer.append([v.numerator * (scale // v.denominator) for v in row])
        denom *= scale
    sign, old = 1, 1
    for i in range(m-1):
        if not numer[i][i]:
            for z in range(i+1,m):
                if numer[z][i]:
                    numer[i],numer[z] = numer[z],numer[i]
                    sign = -sign
                    break
            else:
                return F(0)
        for j in range(i+1,m):
            for k in range(i+1,m):
                num = numer[i][i]*numer[j][k] - numer[j][i]*numer[i][k]
                numer[j][k], rem = divmod(num,old)
                check(rem==0, 'inexact Bareiss division')
        old = numer[i][i]
    return F(sign*numer[-1][-1],denom)


def pd(rows):
    check(list(map(tuple,rows)) == list(zip(*rows)), 'not symmetric')
    for size in range(1,len(rows)+1):
        check(bareiss([row[:size] for row in rows[:size]])>0,
              'nonpositive leading principal minor')


I = range(8)
T = range(1,8)
freq = list(range(1,16,2))


def mat(fn):
    return [[fn(i,j) for j in I] for i in I]


def operators(coupling):
    """Accumulate both frequency signs in dimensionless units h=1."""
    A = mat(lambda i,j: F(0))
    B = mat(lambda i,j: F(0))
    for i,w in enumerate(freq):
        for z in range(-15,16,2):
            j = (abs(z)-1)//2
            value = F(16,16+(w-z)**2)*coupling
            A[i][j] += value - (F(1,5) if abs(z)<4 else 0)
            B[i][j] += value if z>0 else -value
    check(all(B[i][j]==B[j][i]>=0 for i in I for j in I), 'normal matrix')
    D = [w+sum(b) for w,b in zip(freq,B)]
    M = mat(lambda i,j: (D[i] if i==j else 0)-A[i][j])
    return A,B,D,M


def determinant_check():
    """Interpolate at integers in the transformed variable by differences."""
    left,right = F('1.13'),F(2)
    for c in (F(0),left):
        M = operators(c)[3]
        pd(mat(lambda i,j: M[i][j]+M[j][i]))
    values = []
    for k in range(10):
        theta = (left+k*right)/(1+k)
        values.append((1+k)**8*bareiss(operators(theta)[3]))
    # Newton basis binomial(x,k). Degree at most eight by affinity.
    poly, basis = [F(0)]*9, [F(1)]
    for k in range(9):
        for j,v in enumerate(basis):
            poly[j] += v*values[0]
        values = [b-a for a,b in zip(values,values[1:])]
        nxt = [F(0)]*(k+2)
        for j,v in enumerate(basis):
            nxt[j] -= k*v/(k+1)
            nxt[j+1] += v/(k+1)
        basis = nxt
    check(values==[0] and poly[-1]==bareiss(operators(right)[3]),'degree')
    check(poly[0]>0 and max(poly[1:])<0,'determinant sign pattern')
    print('Transformed coefficients',*[float(p) for p in poly])
    points = [F('1.1562336601'),F('1.1562336602')]
    vals = [bareiss(operators(x)[3]) for x in points]
    check(left<points[0]<points[1]<F('1.15624') and vals[0]>0>vals[1],
          'onset bracket')
    print('Bracket determinants',*[float(v) for v in vals])


def last_true(predicate):
    """Binary search on a unit interval at eight decimal places."""
    a,b = 0,100000001
    check(predicate(F(0)), 'bad lower limit')
    while b-a>1:
        mid = (a+b)//2
        if predicate(F(mid,10**8)):
            a = mid
        else:
            b = mid
    return F(a,10**8)


def envelope(a,b,k):
    Aa,B,Da,_ = operators(a)
    Ab,_,_,_ = operators(b)
    K = mat(lambda i,j: max(abs(Aa[i][j]),abs(Ab[i][j])))
    sq, lo, hi = [], [0]*8, [1]*8
    for _ in range(k):
        sq, low, high = [], [], []
        for i in I:
            top = sum(K[i][j]*hi[j] for j in I)
            bot = freq[i]+sum(B[i][j]*lo[j] for j in I)
            # Keep the exact rational square, with no rounding on g itself.
            h = (top/bot)**2
            sq.append(h)
            low.append(last_true(lambda z: z*z*(1+h)<=1))
            high.append(1-last_true(lambda z: (1-z)**2*(1+h)>=h))
        lo,hi = low,high
    return K,sq,lo


def pivot_check():
    a,b = F('1.13'),F('1.15624')
    K,sq,lo = envelope(a,b,2)
    _,B0,D0,_ = operators(a)
    _,B1,D1,_ = operators(b)
    p = [100,34,24,14,9,6,4,3]
    r = [100,38,15,6,3,3,3,3]
    check(sq[0]<7, 'pivot size')
    col = min((D0[j]*p[j]-sum(K[i][j]*p[i] for i in I))/100 for j in T)
    row = min(((freq[i]+sum(B0[i][j]*lo[j] for j in I))*r[i]-
               sum(K[i][j]*r[j] for j in I))/100 for i in T)
    # Sum the absolute convolution bound by source row.
    t = [F(1)] + [F(8*r[j]**2,10000) for j in T]
    rest = sum(p[i]*r[i]*(sum(t[j]*B1[i][j] for j in I) +
               (t[i]*D1[i] if i else 0)) for i in I)/10000
    bound = D0[0]-rest
    check(col>F('.085') and row>F('.039') and bound>F('.225'), 'pivot margins')
    print('Pivot slacks',float(col),float(row),float(bound))


def residual_check():
    edges = list(map(F,('1.15','1.153','1.155','1.156','1.1562','1.15622')))
    for a,b,count in zip(edges,edges[1:],(2,3,6,12,32)):
        sq = envelope(a,b,count)[1]
        X = operators(a)[3]
        _,_,D,Y = operators(b)
        # For Z=(1-t)X+tY the weighted Gram matrix equals the interpolated
        # endpoint Grams minus t(1-t) times the Gram of the difference.
        def gram(M):
            return mat(lambda i,j: sum(M[k][i]*M[k][j]/(D[k]*sq[k]) for k in I))
        delta = gram(mat(lambda i,j: X[i][j]-Y[i][j]))
        for M in (X,Y):
            G = gram(M)
            pd(mat(lambda i,j: 2*(M[i][j]+M[j][i])+4*G[i][j]-delta[i][j]))
    print('Residual bounds passed on five intervals')


def comparison_check():
    a,b = F('1.15'),F('1.15622')
    q = [70205,18690,7271,2707,641,0,0,0]
    for theta in (a,b):
        M = operators(theta)[3]
        for i in range(5):
            check(sum(M[i][j]*q[j] for j in I)<-98, 'negative direction')
    v = [100000000,26624049,10354513,3837277,863548,1007000,1480000,1700000]
    scores = []
    for part in range(4):
        X,_,D,_ = operators(a+part*(b-a)/4)
        Y,_,E,_ = operators(a+(part+1)*(b-a)/4)
        for i in I:
            worst = 0
            for j in I:
                low,high = 0,0
                for k in I:
                    # Quotient bounds from Bernstein coefficients in t in
                    # [0,1]. The denominator coefficients are positive.
                    values = (X[i][k]*X[k][j]/D[k],Y[i][k]*Y[k][j]/E[k],
                              (X[i][k]*Y[k][j]+Y[i][k]*X[k][j])/(D[k]+E[k]))
                    low += min(values)
                    high += max(values)
                worst += max(low,-high,0)*v[j]
            scores.append(worst/(E[i]*v[i]))
    check(min(scores)>F('1.002'), 'two-step obstruction')
    print('Two-step lower ratio',float(min(scores)))


if __name__=='__main__':
    determinant_check()
    pivot_check()
    residual_check()
    comparison_check()
    print('Independent rational checks passed.')
