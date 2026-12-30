import csv,unittest
from fractions import Fraction as F
from pathlib import Path
from scale import directed

class ScaleChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with Path(__file__).with_name('scale.csv').open() as fp:
            cls.data={r['panel']:r for r in csv.DictReader(fp)}

    def test_round(self):
        for v in (F(1,7),F(-9,17),F(0),F(1,10**10)):
            self.assertLessEqual(F(directed('test_lo',v)),v)
            self.assertGreaterEqual(F(directed('test_hi',v)),v)

    def test_coverage(self):
        self.assertEqual(set(self.data),set('Al0 Al10 Al20 Al30 C0 C05 C10 C12.5 CaC6'.split()))
        self.assertEqual(sum(r['finite_optimum']=='unique low fill' for r in self.data.values()),8)
        self.assertEqual(self.data['CaC6']['finite_optimum'],'unproven')

    def test_scale(self):
        best=self.data['C05']
        self.assertGreater(F(best['factor_lo']),F('7.57279'))
        self.assertLess(F(best['factor_hi']),F('7.57303'))
        for p,r in self.data.items():
            if p!='C05':
                self.assertLess(F(best['factor_hi']),F(r['factor_lo']))
            self.assertLess(F(r['possible_gain_pct_hi']),F('.667'))
            self.assertLess(F(r['score_hi']),F('.132052'))
            self.assertLessEqual(F(r['score_hi']),F(r['envelope_hi']))
            self.assertLess(F(r['score_lo']),F(r['score_hi']))
            self.assertLessEqual(F(r['score_lo'])*F(r['factor_lo']),1)
            self.assertGreaterEqual(F(r['score_hi'])*F(r['factor_hi']),1)

    def test_witness(self):
        for p,r in self.data.items():
            if p=='CaC6':
                continue
            self.assertGreater(F(r['min_diff_lo']),0)
            self.assertLess(F(r['complement_hi']),F(r['extreme_lo']))
            self.assertLessEqual(F(r['extreme_hi']),F(r['score_hi']))
            self.assertGreater(F(r['extreme_lo']),F(r['origin_hi']))

if __name__=='__main__':
    unittest.main()
