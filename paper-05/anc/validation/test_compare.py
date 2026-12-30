import unittest
import itertools
import numpy as np
from compare import prepare, operators, direct, floor, project, models, p, calibration


class Validation(unittest.TestCase):
    def test_enumerated_adversary(self):
        e=np.array([9.,45.,72.,154.])
        d=np.array([.3,.7])
        a=project(np.arange(1.,17.).reshape(4,2,2)/41,d)
        b,u,k=operators(e,a,d,6,2048)
        f=prepare(e,a,d)
        rows=f.sum(axis=2)
        cross=f[:,0,1].sum()
        cap=rows.min(axis=1)
        exact=p.floors(e,cap,cross,6)[1]
        approx=p.fold(floor(e,cap,cross,6,2048))
        self.assertGreater(np.linalg.eigvalsh(exact-approx).min(),-1e-11)
        self.assertLess(np.linalg.norm(exact-approx,2),.001)
        seen=0
        for x in p.vertices(cap,cross):
            case=np.stack([rows[:,0]-x,x,x,rows[:,1]-x],axis=1).reshape(-1,2,2)/d[None,:,None]
            self.assertLess(p.top(direct(e,case,d,6)-u),1e-10)
            seen+=1
        self.assertGreater(seen,2)

    def test_three_band_alternatives(self):
        e=np.array([20.,100.,170.])
        d=np.array([.2,.3,.5])
        f=np.ones((3,3,3))*.02
        a=f/d[None,:,None]
        b,u,k=operators(e,a,d,5,512)
        p.close(k,direct(e,a,d,5))
        for i,j in itertools.combinations(range(3),2):
            for shift in itertools.permutations([-.019,0.,.019]):
                dx=np.asarray(shift)
                g=f.copy()
                g[:,i,j]+=dx
                g[:,j,i]+=dx
                g[:,i,i]-=dx
                g[:,j,j]-=dx
                self.assertLess(p.top(direct(e,g/d[None,:,None],d,5)-u),1.e-10)

    def test_grid_and_positivity(self):
        e=np.array([15.,65.,120.])
        a=np.ones((3,2,2))
        d=np.ones(2)
        for bad in [-1.,np.nan,1.1]:
            z=a.copy()
            z[0,0,1]=bad
            with self.assertRaises(ValueError):
                prepare(e,z,d)
        with self.assertRaises(ValueError):
            prepare(e[::-1],a,d)
        with self.assertRaises(ValueError):
            floor(e,d,7,5,32)

    def test_identity_limit(self):
        e=np.array([23.,60.])
        a=np.tile(np.eye(2),(2,1,1))
        b,u,k=operators(e,a,np.ones(2),4,32)
        p.close(b,u)
        p.close(k,b)

    def test_all_panels(self):
        self.assertEqual(len(list(models())),9)
        rows=calibration()
        self.assertEqual(len(rows),24)
        self.assertLess(max(abs(r['relative']) for r in rows),.08)

if __name__=='__main__':
    unittest.main()
