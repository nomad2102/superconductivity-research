import unittest
from stress import relax
from compare import direct, prepare, p, project
import numpy as np


class Stress(unittest.TestCase):
    def test_perturbed_flows(self):
        rng=np.random.default_rng(132)
        for dim in (2,3):
            d=np.linspace(.15,.42,dim)
            e=np.array([14.,53.,119.,151.])
            a=project(rng.uniform(.005,.2,size=(len(e),dim,dim)),d)
            u,full,_=relax(e,a,d,9,64,.1)
            for _ in range(30):
                g=rng.choice([-.1,.1],a.shape)
                trial=a*(1+.5*(g+g.transpose(0,2,1)))
                prepare(e,trial,d)
                mat=direct(e,trial,d,9)
                # A sign-independent spectral test and a separate positive-form test.
                q=np.abs(rng.normal(size=mat.shape[0]))
                self.assertGreaterEqual(q @ (u-mat) @ q,-1.e-11)
                self.assertLessEqual(p.top(mat),p.top(u)+1.e-11)
                self.assertLessEqual(p.top(direct(e,trial,d,18)),full+1.e-11)

    def test_uncertain_only_at_supported_lines(self):
        a=np.tile(np.eye(2),(2,1,1))
        for delta in [-.1,1.,1.1]:
            with self.assertRaises(ValueError):
                relax(np.array([10.,70.]),a,np.ones(2),4,64,delta)

if __name__=='__main__':
    unittest.main()
