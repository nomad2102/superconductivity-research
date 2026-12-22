"""Independent full-space traces, small field sums and sampler checks."""

import csv
import itertools
import math
import unittest
from fractions import Fraction as F

import hopping as h
import sample_dimer as sampler
import numpy as np


def records(name):
    with (h.HERE / name).open(newline="", encoding="utf-8") as file:
        return list(csv.DictReader(file))


def ladder(sites, i, positive):
    """Use site-major ordering with both spins interleaved."""
    size = 1 << (2 * sites)
    x = np.zeros((size, size))
    for j in range(size):
        if j & (1 << i):
            sign = (-1)**((j % (1 << i)).bit_count())
            x[j ^ (1 << i), j] = 1 if positive else sign
    return x


def ed(graph, g, nu, positive, half=100, d=.05):
    a = graph.sites
    ops = [ladder(a, i, positive) for i in range(2 * a)]
    pairs = [ops[2*i+1] @ ops[2*i] for i in range(a)]
    n = sum(op.T @ op for op in ops)
    singles = n - 2*sum(p.T @ p for p in pairs)
    k = -sum(t * ops[2*i+s].T @ ops[2*j+s]
             for i, j, t in graph.edges for s in range(2))
    e, v = np.linalg.eigh(k + k.T - nu*n)
    step = ((v * np.exp(-d*e)) @ v.T) * np.exp(-d*g*singles.diagonal()/2)
    u = np.linalg.matrix_power(step, half)
    z = np.trace(u @ u)

    def trace(op):
        return np.trace(u @ op @ u @ op.T)

    return dict(Z=z, density=np.trace(u @ u @ n)/(a*z), pair=trace(sum(pairs))/(a*z),
                eta=trace(sum((-1)**i * p for i, p in enumerate(pairs)))/(a*z),
                majorant_trace=trace(sum(ops[::2])))


class Certificates(unittest.TestCase):
    def test_all_against_site_major_trace(self):
        rows = records("certificates.csv")
        self.assertEqual(len(rows), 12)
        graphs = {g.name: g for g in (h.DIMER, h.SQUARE, h.TORUS)}
        for row in rows:
            graph, g, nu = graphs[row["graph"]], -int(row["U"]), float(row["nu"])
            f = ed(graph, g, nu, False)
            b = ed(graph, g, nu, True)
            f["majorant_trace"] = b["majorant_trace"]
            f["acceptance"] = f["Z"] * (1+f["pair"]) / (b["Z"] * (1+b["pair"]))
            for key, expected in f.items():
                lo, hi = F(row[key + "_lo"]), F(row[key + "_hi"])
                self.assertLessEqual(lo, hi)
                self.assertLessEqual(hi - lo, F(1, 10**16))
                self.assertTrue(math.isclose(float(lo), expected, rel_tol=2e-8),
                                (row["graph"], row["U"], key, lo, expected))
            if row["setting"] == "matched":
                self.assertAlmostEqual(f["density"], .75, delta=2e-6)
            wanted = (1-f["density"]) / (2*math.sinh(-10*nu))
            self.assertAlmostEqual(f["eta"], wanted, delta=1e-10)

    def test_recompute_dimer_bounds(self):
        results = itertools.islice(h.rows(), 4)
        for actual, saved in zip(results, records("certificates.csv")[:4], strict=True):
            self.assertEqual({k: str(v) for k, v in actual.items()}, saved)
            if actual["U"] == -10:
                self.assertLess(float(saved["prob_abs_100000000_hi"]), .001925)
            else:
                self.assertLess(float(saved["prob_half_10000_hi"]), .025)

    def test_exponential_guard_and_rounding(self):
        with self.assertRaises(ValueError):
            h.exp_floor([[3]], 2)
        for value in (F(2, 7), F(1, 5), F(10**32 + 1, 47), F(1, 10**25)):
            self.assertLessEqual(F(h.decimal_edge(value, False)), value)
            self.assertGreaterEqual(F(h.decimal_edge(value, True)), value)
            self.assertGreater(h.sqrt_upper(value)**2, value)


class Sampler(unittest.TestCase):
    def test_enumerate_all_four_slice_fields(self):
        # Four possible sign pairs in each slice, two slices per half.
        g, nu = 5, F("-0.3")
        model = sampler.Dimer(g, float(nu), h=2)
        signs = np.array(list(itertools.product(range(4), repeat=4)))
        m = model.slices[signs]
        a, b = m[:, 1] @ m[:, 0], m[:, 3] @ m[:, 2]
        lam = math.acosh(math.exp(.05*g/2))
        r = np.exp(-.05*g*4 - lam*np.array([-2, 0, 0, 2])[signs].sum(axis=1))
        z, x, xhat = sampler.insertions(a, b)
        num = sum(np.einsum("ijk,ikj->i", b @ abs(c), a @ abs(d).T)
                  for c in sampler.ANN for d in sampler.ANN)
        result = h.evaluate(h.DIMER, g, nu, half_slices=2)
        total = np.mean(r*z)
        self.assertAlmostEqual(total, float(result["Z"][0]))
        self.assertAlmostEqual(np.mean(r*x)/total, float(result["pair"][0]))
        self.assertAlmostEqual(np.mean(r*np.sqrt(z)*num), float(result["majorant_trace"][0]))
        self.assertLess(np.mean(r*np.sqrt(z*x))/total, float(result["half_bound"]))
        self.assertTrue(np.all(x <= xhat + 1e-13))
        accept = (z + x) / (z + xhat)
        weights = r * (z+xhat)
        self.assertAlmostEqual(np.average(accept, weights=weights), float(result["acceptance"][0]))
        joint = np.average(x/(z+x), weights=weights*accept)
        self.assertAlmostEqual(joint/(1-joint), float(result["pair"][0]))
        # Check the pre-kinetic Ising conditional and the occupation proposal.
        for k in range(4):
            bits = np.array([k & 1, k >> 1])
            prior = np.prod(np.where(bits, model.plus, 1-model.plus), axis=1)
            weight = math.exp(-.05*g - lam*(2*bits.sum()-2)) / 4
            physical = weight*np.kron(model.slices[k], model.slices[k])
            np.testing.assert_allclose(model.transfer*prior, physical, rtol=1e-13)
        half = model.half
        proposal = np.trace(half@half) + np.trace(half@sampler.PAIR_ABS@half@sampler.PAIR_ABS.T)
        self.assertAlmostEqual(proposal, weights.mean())

    def test_rejection_with_nonzero_cost(self):
        # At zero interaction the response is constant over fields.
        model = sampler.Dimer(0, -.3, h=20)
        direct, _ = model.draw(190, 128, False)
        bounded, proposals = model.draw(191, 2048, True)
        expected = ed(h.DIMER, 0, -.3, False, half=20)["pair"]
        np.testing.assert_allclose(direct, expected, rtol=1e-13)
        np.testing.assert_allclose(bounded/(1-bounded), expected, rtol=1e-13)
        self.assertGreater(proposals, len(bounded))
        acc = h.evaluate(h.DIMER, 0, F("-.3"), half_slices=20)["acceptance"]
        self.assertAlmostEqual(len(bounded)/proposals, float(acc[0]), delta=.025)

    def test_sampling_record(self):
        rows = records("samples.csv")
        self.assertEqual(len(rows), 4)
        for row, ref in zip(rows, records("certificates.csv")[:4], strict=True):
            self.assertEqual((row["U"], row["nu"]), (ref["U"], ref["nu"]))
            n, m = int(row["joint_draws"]), float(row["joint_bounded_mean"])
            self.assertEqual(n, int(row["joint_proposals"]) - int(row["joint_rejections"]))
            self.assertEqual(n, 10000)
            self.assertAlmostEqual(float(row["joint_estimate"]), m/(1-m))
            lo, hi = sampler.interval(m, n)
            self.assertAlmostEqual(lo, float(row["joint_lower"]))
            self.assertAlmostEqual(hi, float(row["joint_upper"]))
            self.assertLess(lo, float(ref["pair_lo"]))
            self.assertGreater(hi, float(ref["pair_hi"]))


if __name__ == "__main__":
    unittest.main()
