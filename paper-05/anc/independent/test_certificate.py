"""Algebra, interval and regression checks. Runs without invoking the old solver."""
import os
import unittest
from decimal import Decimal as D, localcontext
from fractions import Fraction as F

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"

from audit import audit
from bounds import (Q, PI_LO, PI_HI, exp_minus, fill, fixed, lags, mixed_square,
                    price_table, sines, top2)
from head import assemble, eigen
from models import panels


class Intervals(unittest.TestCase):
    def test_exp_prices(self):
        # A separately evaluated 70-digit sanity check, outside the proof.
        with localcontext() as ctx:
            ctx.prec = 70
            for z in (F(1, 97), F(2), F(11, 7), F(64)):
                x = D(z.numerator)/D(z.denominator)
                a, b = exp_minus(z/512)
                self.assertTrue(a <= Q*(-x/512).exp() <= b)
                table, width = price_table([z], 512)
                for j in (0, 1, 256, 511):
                    s = x*j/512
                    true = Q*x*(s.exp()+(-s).exp())/(x.exp()-(-x).exp())
                    self.assertTrue(table[j][0] <= true <= table[j][0]+width)
                self.assertLess(width, Q//10**16)
        with self.assertRaises(ValueError):
            exp_minus(F(1, 4))

    def test_sines(self):
        self.assertTrue(PI_LO <= F("3.1415926535897932384626433832795")*Q <= PI_HI)
        for m in (4, 8, 256, 2048):
            table, width = sines(m)
            self.assertLess(width, Q//10**20)
            for j in range(m):
                self.assertTrue(table[j]+table[j+m] <= 0 <= table[j]+table[j+m]+2*width)
                y, x = table[j], table[(j+m//2) % (2*m)]
                self.assertLessEqual(abs(y*y+x*x-Q*Q), 4*width*(Q+width))
            self.assertTrue(2*table[m//4]**2 <= Q*Q <= 2*(table[m//4]+width)**2)
        with self.assertRaises(ValueError):
            sines(15)

    def test_staircase(self):
        moments = lags([0, Q], 0, 8)
        self.assertEqual(moments[0], (Q//2, Q//2))
        for k, (a, b) in enumerate(moments[1:], 1):
            s = (0, 1, 0, -1)[k % 4]
            for pi in (PI_LO, PI_HI):
                self.assertTrue(a*k*pi <= s*Q*Q <= b*k*pi)
        self.assertEqual(lags([3*Q]*8, 0, 4), [(3*Q, 3*Q)]+[(0, 0)]*3)

    def test_capacity_roundoff(self):
        prices = [F(7, 3), F(7, 3), F(2, 5), F(51, 13)]
        limits = [F(1, 11), F(2, 7), F(3, 7), F(1, 17)]
        total = sum(limits)
        low = [fixed(x)[0] for x in prices]
        caps = [fixed(x)[1] for x in limits]
        a, b = fixed(total)
        order = sorted(range(4), key=low.__getitem__)
        minimum = fill(low, order, caps, a)
        exact = Q*sum(x*y for x, y in zip(prices, limits))
        deficit = b-a+sum(h-fixed(x)[0] for x, h in zip(limits, caps))
        radius = 1+F(deficit*max(low)+b, Q)
        self.assertTrue(minimum <= exact <= minimum+radius)
        self.assertEqual(fill(low, order, caps, 0), 0)
        with self.assertRaises(ValueError):
            fill(low, order, caps, sum(caps)+1)


class Operators(unittest.TestCase):
    def test_congruence(self):
        # Exact artificial lag functions with direct physical channel assembly.
        f = [[[9, 4, 2, 1], [3, 2, 1, 0]], [[3, 2, 1, 0], [8, 5, 2, 1]]]
        r = [[sum(t) for t in zip(*row)] for row in f]
        rows = [[fixed(v) for v in row] for row in r]
        pair = {(0, 1): list(map(fixed, f[0][1]))}
        lo, hi, g = assemble(rows, pair, [2, 7])
        self.assertEqual(g, [2, 6, 7, 21])
        self.assertEqual(lo, hi)
        for row in range(4):
            for col in range(4):
                i, h = divmod(row, 2)
                j, k = divmod(col, 2)
                entry = f[i][j][abs(h-k)]+f[i][j][h+k+1]
                if row == col:
                    entry -= r[i][0]+2*sum(r[i][1:h+1])
                self.assertEqual(lo[row][col], Q*entry)

    def test_signed_deflation(self):
        # Signed off-diagonal. Row sums are 4, other eigenvalues 3.5 and 1.
        v = Q//4
        a = [[13*v, -v, 4*v], [-v, 13*v, 4*v], [4*v, 4*v, 8*v]]
        low, high = eigen(a, a, [1, 1, 1])
        self.assertTrue(low <= 4 <= high)
        self.assertLess(high-low, F(1, 10**12))
        # Even an adversarial positive trial must give a correct inclusion.
        low, high = eigen(a, a, [1, 1, 1], lambda mat, g: [8, 1, 1])
        self.assertTrue(low <= 4 <= high)
        for bad in ([1, 1, 0], [1, 1, 1.0], [1, 2]):
            with self.assertRaises(ValueError):
                eigen(a, a, [1, 1, 1], lambda mat, g: bad)

    def test_infinite_remainder(self):
        for n in (1, 3, 12):
            c, r = F(13, 4), F(5, 4)
            def f(k):
                return min(r, c/k**2)
            actual = sum((f(j-i)+f(j+i+1))**2/((2*i+1)*(2*j+1))
                         for i in range(n) for j in range(n, 20*n))
            self.assertLess(actual, mixed_square(c, r, n))
        # The top of [[2, sqrt(2)], [sqrt(2), 1]] is 3.
        self.assertLessEqual(top2(F(2), F(2), F(1), False), 3)
        self.assertGreaterEqual(top2(F(2), F(2), F(1), True), 3)

    def test_feasible_alternative(self):
        p = next(panels({"Al20"}))
        values = p.low_energy()[0, 1]
        caps = p.capacity((0, 1))
        self.assertEqual(sum(values), F(47547, 2000))
        self.assertEqual(sum(values), sum(p.pairs[0, 1]))
        self.assertEqual(values[:117], caps[:117])
        self.assertTrue(0 < values[117] < caps[117])
        self.assertEqual(p.energy[117], F("58.75"))
        self.assertEqual(sum(values[118:]), 0)

    def test_archive(self):
        labels = audit(verbose=False)
        self.assertEqual(labels["envelope"] + labels["sharper"], 32)


if __name__ == "__main__":
    unittest.main()
