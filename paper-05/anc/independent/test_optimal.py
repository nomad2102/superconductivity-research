"""Regression and algebra checks for the separate optimality test."""
import csv
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

from audit import records
from bounds import Q
from certify import OUTPUT
from head import assemble
from models import Panel, panels
from optimal import FILE, LABELS, extreme, optimality


class Checks(unittest.TestCase):
    def test_cone(self):
        # Nontrivial folded finite section, including the last prefix.
        c = lambda k: F(7, 7+2*k*k)
        for h in range(8):
            prefix = [sum(c(n-m)+c(n+m+1) for m in range(h+1)) for n in range(8)]
            for n in range(7):
                self.assertEqual(prefix[n]-prefix[n+1], c(n-h)-c(n+h+2))
                self.assertGreaterEqual(prefix[n], prefix[n+1])

    def test_extreme_fills(self):
        p = Panel("three lines", [1, 2, 3], [1, 2],
                  [[F(2), F(3), F(4)], [F(3), F(2), F(5)]],
                  {(0, 1): [F(1), F(1), F(2)]})
        self.assertEqual(extreme(p, F(3, 4)), [2, 1, 0])
        self.assertEqual(extreme(p, F(3, 4), True), [0, 0, 3])
        p = next(panels({"Al20"}))
        self.assertEqual(extreme(p, F(1)), p.low_energy()[0, 1])
        for eta in (F(19, 21), F(9, 11)):
            for high in (False, True):
                entry = extreme(p, eta, high)
                self.assertEqual(sum(entry), eta*sum(p.pairs[0, 1]))
                self.assertTrue(all(0 <= x <= c for x, c in zip(entry, p.capacity((0, 1)))))

    def test_weighted_laplacian(self):
        r = [[3, 4], [4, 5]]
        u = [2, 1]
        delta = [[2, 1], [1, 2]]
        for z in product((-7, 0, 2), repeat=2):
            left = sum(F(z[i]**2*r[i][j]*u[j], u[i])
                       -z[i]*z[j]*(r[i][j]-delta[i][j])
                       for i in range(2) for j in range(2))
            right = sum(F(z[i]**2*delta[i][j]*u[j], u[i])
                        for i in range(2) for j in range(2))
            self.assertGreaterEqual(left, right)
        self.assertTrue(sum(u[i]*u[j]*delta[i][j]
                            for i in range(2) for j in range(2)) > 0)

    def test_reject_zero_difference(self):
        rows = [[(2*Q, 2*Q), (Q, Q)]]*2
        pair = {(0, 1): [(Q, Q), (Q//2, Q//2)]}
        equal = assemble(rows, pair, [1, 1])
        with self.assertRaisesRegex(ValueError, "Trial difference"):
            optimality(equal, equal, F(1))

    def test_archive(self):
        central = records(OUTPUT)
        selected = {key for key, r in central.items() if r["improved"] in
                    ("envelope", "sharper", "alternative")}
        with FILE.open() as f:
            rows = list(csv.DictReader(f))
        self.assertEqual(len(rows), 99)
        self.assertEqual({(r["panel"], int(r["T_K"]), int(r["pct"])) for r in rows},
                         {(*k, pct) for k in selected for pct in (0, 5, 10)})
        for r in rows:
            self.assertEqual(tuple(r), LABELS)
            key = r["panel"], int(r["T_K"])
            if r["panel"] != "CaC6":
                self.assertGreater(F(r["min_diff_lo"]), 0)
                self.assertGreater(F(r["low_lo"]), F(r["complement_hi"]))
                self.assertGreater(F(r["low_lo"]), F(r["high_hi"]))
                self.assertGreaterEqual(F(r["comparison_hi"]), F(r["low_lo"]))
                self.assertLess(F(r["comparison_hi"])-F(r["low_lo"]), F(1, 10**7))
                if r["pct"] == "0":
                    self.assertGreater(F(r["low_lo"]), F(central[key]["W_hi"]))
            if r["status"] == "excluded":
                self.assertLess(F(r["upper_hi"]), 1)
            else:
                self.assertEqual(r["status"], "witness")
                self.assertGreater(F(r["low_lo"]), 1)
            self.assertLessEqual(F(r["low_hi"]), F(r["upper_hi"]))
        self.assertEqual(Counter(int(r["pct"]) for r in rows if r["status"] == "excluded"),
                         {0: 32, 5: 23, 10: 15})


if __name__ == "__main__":
    unittest.main()
