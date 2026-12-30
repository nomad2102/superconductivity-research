import unittest
import numpy as np
import pilot as p
from tail import row_constant, tail_terms, ceiling

class TestTail(unittest.TestCase):
    def test_small_sections_and_nonuniform_rows(self):
        # Synthetic reciprocal channels, with thermal-scale and hard lines.
        gen=np.random.default_rng(1073)
        for i in range(6):
            E=np.array([0.1,61.,362.])
            ss,sp,pp=gen.uniform(0.,1.,size=(3,3))
            chan=[(E,w) for w in [ss,sp,p.R*sp,pp]]
            C=row_constant(chan)
            f=[w@p.transfers(e,80) for e,w in chan]
            A=p.direct(f)
            for n in [1,2,4,18]:
                h=np.r_[:n,80:80+n]
                t=np.r_[n:80,80+n:160]
                x,d=tail_terms(C,n)
                self.assertLessEqual(p.top(A[np.ix_(t,t)]),d+1e-12)
                self.assertLessEqual(np.linalg.norm(A[np.ix_(h,t)],ord=2),x+1e-12)
                self.assertLessEqual(p.top(A),ceiling(p.top(A[np.ix_(h,h)]),x,d)+1e-12)

    def test_cancellation_on_truncated_grid(self):
        # The missing row mass consists of two explicit positive tails.
        size=17
        E=np.array([0.4,45.,151.])
        ss,sp,pp=np.array([[.7,.2,.1],[0,.9,.3],[.4,.6,.8]])
        f=[w@p.transfers(E,size) for w in [ss,sp,p.R*sp,pp]]
        A=p.direct(f)
        w=np.sqrt(2*np.arange(size)+1)
        weights=np.r_[np.sqrt(p.R)*w,w]
        rows=A@weights/weights
        for i,r in enumerate([f[0]+f[1],f[2]+f[3]]):
            for n in range(size):
                raw=2*r[n+1:].sum()-r[size-n:].sum()-r[size+n+1:].sum()
                self.assertAlmostEqual(rows[i*size+n],raw/(2*n+1),places=12)

    def test_zero_and_invalid_moments(self):
        self.assertEqual(tail_terms(0.,2),(0.,0.))
        self.assertEqual(ceiling(.6,0.,0.),.6)
        for c,n in [(1,0),(-1,2),(np.inf,3)]:
            with self.assertRaises(ValueError):
                tail_terms(c,n)

    def test_known_moment(self):
        E=np.array([2*np.pi*p.KT])
        ch=[(E,np.array([v])) for v in [1,.5,.5*p.R,3.]]
        self.assertAlmostEqual(row_constant(ch),3+.5*p.R)

if __name__=='__main__':
    unittest.main()
