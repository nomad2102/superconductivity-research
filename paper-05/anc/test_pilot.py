"""Small deterministic checks independent of the MgB2 figures."""
import unittest
import pilot as p
import numpy as np


class TestBounds(unittest.TestCase):
    def test_vertices(self):
        cap = np.array([0., 1., 1., 1.])
        corners = list(p.vertices(cap, 2.))
        self.assertEqual(len(corners), 3)
        self.assertEqual(len(set(map(tuple, corners))), 3)
        self.assertEqual(len(list(p.vertices(cap, 1.5))), 6)
        for t in (0., 3.):
            self.assertEqual(len(list(p.vertices(cap, t))), 1)
        with self.assertRaises(ValueError):
            list(p.vertices(cap, 4.))

    def test_forced(self):
        cap = np.array([.2, .4, .1])
        e = np.array([8., 92., 153.])
        c = p.transfers(e, 7)
        for x in (cap, cap*0):
            _, mat = p.floors(e, cap, x.sum(), 7)
            p.close(mat, p.fold(x @ c))
            a = p.single((cap + .3) @ c)
            b = p.single((cap + .1) @ c)
            base = np.block([[a, 0*a], [0*b, b]])
            p.close(p.top(base-np.kron(p.BAND, mat)), max(
                p.top(base-np.kron(p.BAND, p.fold(v @ c)))
                for v in p.vertices(cap, x.sum())))

    def test_pointwise_minimum(self):
        # Independent Gauss integration. Minimize over vertices, not by sorting.
        cap = np.array([.2, .4, .1])
        e = np.array([15., 75., 170.])
        z = e/(2*p.KT)
        points = p.cuts(z)
        self.assertEqual(len(points), 5)
        x = np.array(list(p.vertices(cap, .23)))
        nodes, weights = np.polynomial.legendre.leggauss(32)
        f = np.arange(12) * np.pi
        integral = np.zeros(12)
        for a, b in zip(points, points[1:]):
            t = (a+b + nodes*(b-a))/2
            cost = np.cosh(t[:, None]*z)*z/np.sinh(z)
            opt = np.min(cost @ x.T, axis=1)
            integral += (weights*opt) @ np.cos((1-t[:, None])*f)*(b-a)/2
        constant, relaxed = p.floors(e, cap, .23, 6)
        p.close(relaxed, p.fold(integral))
        self.assertGreater(np.linalg.eigvalsh(relaxed-constant)[0], 0)

    def test_equal_rows(self):
        # A common mode incurs exactly zero penalty even with unequal band weights.
        c = p.transfers(np.array([42., 83.]), 5)
        a = np.array([.3, .4]) @ c
        y = np.array([.2, .1]) @ c
        mat = p.direct([a-y, y, p.R*y, a-p.R*y])
        p.close(p.top(mat), p.top(p.single(a)))
        with self.assertRaises(AssertionError):
            p.direct([a-y, y, y, a-y])


if __name__ == "__main__":
    unittest.main()
