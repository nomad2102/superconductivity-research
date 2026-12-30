import csv
import unittest
from decisions import ROOT, models, thermal, p, scan, operators, scalar, project
import numpy as np


class Decisions(unittest.TestCase):
    def test_temperature_restored(self):
        before=p.KT
        with self.assertRaises(RuntimeError):
            with thermal(30):
                self.assertAlmostEqual(p.KT,before/10)
                raise RuntimeError()
        self.assertEqual(p.KT,before)

    def test_300K_agrees_with_existing_rows(self):
        with (ROOT.parent/'validation/scores.csv').open() as stream:
            refs={r['panel']:r for r in csv.DictReader(stream) if r['choice']=='mean' and r['slices']=='2048'}
        for model in models():
            r=scan(model,300,64,2048)
            ref=refs[r['panel']]
            for a,b in [('U','upper'),('head_D','D'),('feasible','known')]:
                self.assertAlmostEqual(r[a],float(ref[b]),places=10)

    def test_constant_floor_single_line(self):
        d=np.array([.3,.7])
        e=np.array([100.])
        a=project(np.array([[[.4,.21],[.09,.32]]]),d)
        with thermal(45):
            b,u,known=operators(e,a,d,8,1024)
            s=scalar(e,a,d,8,b)
            z=100/(2*p.KT)
            expected=.21*z/np.sinh(z)*np.kron(np.array([[1,-np.sqrt(3/7)],[-np.sqrt(3/7),3/7]]),np.diag(1/(2*np.arange(8)+1)))
            p.close(b-s,expected)
            for x in [b-s,s-u,u-known]:
                self.assertGreaterEqual(np.linalg.eigvalsh(x).min(),-1.e-10)

    def test_two_grid_bookkeeping(self):
        def rows(f):
            with (ROOT/f).open() as fp:
                return {(r['panel'],int(r['T_K'])):r for r in csv.DictReader(fp)}
        fine=rows('full.csv')
        coarse=rows('scan.csv')
        self.assertEqual(set(coarse),set(fine))
        self.assertEqual(len(fine),270)
        self.assertEqual({k for k,c in coarse.items() if float(c['U'])<1<=float(c['D'])},set(rows('refined.csv')))
        for k in fine:
            self.assertGreaterEqual(float(fine[k]['feasible'])+1.e-10,float(coarse[k]['feasible']))
            for row in [fine[k],coarse[k]]:
                self.assertEqual(int(row['gain_S']),int(float(row['U'])<1<=float(row['S'])))
                self.assertLessEqual(float(row['feasible']),float(row['U'])+1.e-10)

if __name__=='__main__':
    unittest.main()
