"""Independent site-major traces, exhaustive field sums and sampler controls."""

import csv
import math
import unittest
from itertools import product
from fractions import Fraction as F

import certify as c
import sample
from sample import np


def records(filename):
    with (c.HERE/filename).open(newline="", encoding="utf-8") as file:
        return list(csv.DictReader(file))


def site_major(a, g, nu, h=100, d=.05):
    """Independent spin-interleaved basis, signed hopping and adjacent pair."""
    up = sum(1 << (2*i) for i in range(a))
    sectors = {}
    for mask in range(4**a):
        sector = (mask & up).bit_count(), (mask & (2*up)).bit_count()
        sectors.setdefault(sector, []).append(mask)
    powers, energies, weights = {}, {}, {}
    for key, basis in sectors.items():
        index = {m: j for j, m in enumerate(basis)}
        mat = np.eye(len(basis))*nu*sum(key)
        singles = []
        for j, m in enumerate(basis):
            singles.append(((m ^ (m >> 1)) & up).bit_count())
            for i in range(2*a-2):
                if (m >> i) & 5 in (1, 4):
                    sign = -1 if m & (2 << i) else 1
                    mat[index[m ^ (5 << i)], j] = sign
        e, v = np.linalg.eigh(mat)
        kinetic = (v*np.exp(d*e))@v.T
        root = np.exp(-d*g*np.array(singles)/4)
        symmetric = root[:, None]*kinetic*root
        energies[key] = -math.log(np.linalg.eigvalsh(symmetric)[-1])/d
        half = np.linalg.matrix_power(kinetic*root**2, h)
        powers[key] = half
        weights[key] = np.trace(half@half)
    z = sum(weights.values())
    def trace(pair, absolute, end):
        value = 0.
        for (u, v), high in powers.items():
            target = u-1, v-pair
            if target not in powers:
                continue
            low = powers[target]
            links = np.zeros((len(low), len(high)))
            for j, m in enumerate(sectors[u, v]):
                for i in range(1 if end else a):
                    bit = (3 if pair else 1) << (2*i)
                    if (m & bit) == bit:
                        links[sectors[target].index(m ^ bit), j] = 1
            x, y = (abs(low), abs(high)) if absolute else (low, high)
            value += np.trace(x@links@y@links.T)
        return value/(z*(a if pair else math.sqrt(a)))
    def gap(k, values):
        return min(e+values[u-1, v-k] for (u, v), e in values.items() if u and v >= k
                   )-2*min(values.values())
    shift = (energies[2, 2]-energies[1, 1])/2
    star = {key: e-shift*sum(key) for key, e in energies.items()}
    margin = min(x for key, x in star.items() if key not in [(1, 1), (2, 2)])-star[1, 1]
    out = dict(Z=z, density=sum(sum(key)*x for key, x in weights.items())/(a*z),
               pair=trace(1, False, False), abs_pair=trace(1, True, False),
               end_pair=trace(1, False, True), lower=trace(0, False, True),
               upper=trace(0, True, False), single_gap=gap(0, energies),
               pair_gap=gap(1, energies), nu_star=nu+shift,
               sector_margin=margin, fixed_density_rate=gap(0, star)/2)
    out["acceptance"] = (1+out["pair"])/(1+out["abs_pair"])
    out["affinity_rate"] = (2*out["single_gap"]-out["pair_gap"])/4
    return out


class ChainTests(unittest.TestCase):
    def test_six_independent_diagonalizations(self):
        rows = records("certificates.csv")
        self.assertEqual(len(rows), 6)
        for row, (a, g) in zip(rows, c.CASES, strict=True):
            nu = float(row["nu"])
            result = site_major(a, g, nu)
            for key in ("lower", "upper"):
                suffix = "lo" if key == "lower" else "hi"
                x = float(row["half_moment_"+suffix])
                self.assertTrue(math.isclose(x, result.pop(key), rel_tol=1e-9))
            for key, expected in result.items():
                lo, hi = F(row[key+"_lo"]), F(row[key+"_hi"])
                self.assertLessEqual(lo, hi)
                self.assertLess(hi-lo, F(1, 10**16))
                self.assertTrue(math.isclose(expected, float(lo), rel_tol=1e-9,
                                             abs_tol=2e-12), (a, g, key, expected, lo))
            self.assertLess(abs(result["density"]-.75), 2e-6)
            self.assertGreater(result["fixed_density_rate"], g/(4*a))
            self.assertLessEqual(result["abs_pair"], ((a+1)**2//4)/a)
            self.assertGreater(result["sector_margin"], 0)

    def test_production_normalizations(self):
        for r in records("certificates.csv"):
            a, g = int(r["sites"]), -int(r["U"])
            model = sample.Chain(a, g, float(r["nu"]))
            z = float(r["Z_lo"])
            for joint in (False, True):
                labels, cdf, mass = model.endpoints(joint)
                self.assertEqual(labels.shape[1], len(cdf))
                self.assertTrue(np.all(np.diff(cdf) >= 0))
                expected = z*(1+joint*float(r["abs_pair_lo"]))
                self.assertTrue(math.isclose(mass, expected, rel_tol=1e-10))
            del model

    def test_all_three_site_four_slice_fields(self):
        a, g, nu, h = 3, 5, F("-.12"), 2
        model = sample.Chain(a, g, float(nu), h=h)
        fields = np.array(list(product(range(2**a), repeat=2*h))).T
        first = model.propagate(fields[:h])
        second = model.propagate(fields[h:])
        z, m, major = model.insertions(first, second)
        sign_sum = np.array([2*s.bit_count()-a for s in range(2**a)])[fields].sum(axis=0)
        r = np.exp(-.05*g*h*a-math.acosh(math.exp(.05*g/2))*sign_sum)
        target = site_major(a, g, float(nu), h)
        self.assertAlmostEqual((r*z).mean(), target["Z"])
        self.assertAlmostEqual((r*m).mean()/target["Z"], target["pair"])
        self.assertAlmostEqual((r*major).mean()/target["Z"], target["abs_pair"])
        self.assertTrue(np.all(m <= major*(1+1e-13)))
        self.assertGreater((major-m).max(), 0)
        half = (r*np.sqrt(m*z)).mean()/target["Z"]
        self.assertLess(target["lower"], half)
        self.assertLess(half, target["upper"])
        proposal = r*(z+major)
        self.assertAlmostEqual(model.endpoints(True)[2], proposal.mean())
        weights = proposal*(z+m)/(z+major)
        mean = np.average(m/(z+m), weights=weights)
        self.assertAlmostEqual(mean/(1-mean), target["pair"])
        # At every pre-hop state, sampling the conditional signs restores KD.
        for k in range(2**a):
            bits = np.array([k >> i & 1 for i in range(a)])
            prob = np.where(bits, model.plus, 1-model.plus).prod(axis=1)
            scalar = math.exp(-.05*g*a/2-math.acosh(math.exp(.05*g/2))
                              *(2*k.bit_count()-a))/(2**a)
            for (u, v), sl in model.sections.items():
                kd = model.powers[1][0, sl, :sl.stop-sl.start]
                path = scalar*np.kron(model.slices[u][k], model.slices[v][k])
                np.testing.assert_allclose(kd*prob[sl], path, rtol=1e-12)

    def test_odd_bridge_and_rejection(self):
        model = sample.Chain(3, 0, -.21, h=11)
        direct, _ = model.draw(198, 200, False)
        joint, proposals = model.draw(199, 3000, True)
        expected = site_major(3, 0, -.21, 11)
        np.testing.assert_allclose(direct, expected["pair"], rtol=1e-12)
        np.testing.assert_allclose(joint/(1-joint), expected["pair"], rtol=1e-12)
        self.assertGreater(proposals, len(joint))
        self.assertAlmostEqual(len(joint)/proposals, expected["acceptance"], delta=.02)

    def test_balanced_sampler(self):
        for r in records("certificates.csv"):
            a, g = int(r["sites"]), -int(r["U"])
            model = sample.Chain(a, g, float(r["nu"]))
            b = model.balance()
            self.assertAlmostEqual(1/b, float(r["abs_pair_lo"]), delta=2e-12)
            mass = model.endpoints(True, b)[2]
            self.assertAlmostEqual(mass/float(r["Z_lo"]), 2, delta=1e-10)
            p = float(r["pair_lo"])
            self.assertGreaterEqual((1+b*p)/2, .5)
            self.assertLessEqual(b*p/(1+b*p), .5)
            del model
        # Move away from a crossing. At g=0 the field estimator is constant.
        model = sample.Chain(3, 0, -2.5, h=37)
        b = model.balance()
        self.assertGreater(b, 100)
        values, proposed = model.draw(400, 2048, True, pair_scale=b)
        target = site_major(3, 0, -2.5, 37)["pair"]
        np.testing.assert_allclose(values/(1-values)/b, target, rtol=1e-12)
        self.assertAlmostEqual(len(values)/proposed, (1+b*target)/2, delta=.02)

    def test_uniform_extreme_fields(self):
        # With a spatially constant field, both halves diagonalize in the
        # open sine basis. Check all four choices of a constant sign per half.
        a, g, nu = 5, 10, -.139592
        model = sample.Chain(a, g, nu)
        k = 2*np.cos(np.arange(1, a+1)*math.pi/(a+1))
        lam = math.acosh(math.exp(.05*g/2))
        s, t = np.array(list(product((-1, 1), repeat=2))).T
        fields = np.tile((np.r_[s, t]+1)*(2**a-1)//2, (100, 1))
        z, pair, major = model.scaled_insertions(fields)
        x = np.exp(5*(nu+k)+100*lam*s[:, None])
        y = np.exp(5*(nu+k)+100*lam*t[:, None])
        expected = ((x/(1+x*y))**2).mean(axis=1)
        np.testing.assert_allclose(pair/z, expected, rtol=1e-12, atol=0)
        self.assertTrue(np.all(major >= pair))

    def test_canonical_bound_and_record(self):
        for g, row in zip((10, 5), records("certificates.csv")[:2], strict=True):
            self.assertEqual(row, {k: str(v) for k, v in c.record(3, g).items()})
            b = c.half_zero(3, g)
            z = {}
            for key, block in b.items():
                ins = [(i, i, 1) for i in range(len(block.center))]
                z[key] = F(c.hp.trace_interval(block, block, ins)[0], c.S**2)
            for (u, v), val in z.items():
                ratio = val/c.root(z[u, u]*z[v, v], True)
                self.assertLessEqual(float(ratio), math.exp(-10*g*(u-v)**2/6)*(1+1e-12))

    def test_log_enclosures(self):
        from decimal import Decimal, localcontext
        with localcontext() as ctx:
            ctx.prec = 85
            for x in (F(2), F(1, 7), F(1), F(10**42, 29), F(1, 10**54)):
                lo, hi = c.logarithm(x)
                expected = F((Decimal(x.numerator)/Decimal(x.denominator)).ln())
                self.assertLessEqual(lo, expected)
                self.assertGreaterEqual(hi, expected)

    def test_sampling_record(self):
        for i, (r, s) in enumerate(zip(records("certificates.csv"), records("samples.csv"),
                                            strict=True)):
            for k in ("sites", "U", "nu"):
                self.assertEqual(r[k], s[k])
            n = int(s["draws"])
            self.assertEqual(n, 10000)
            self.assertEqual(int(s["joint_proposals"])-int(s["joint_rejections"]), n)
            self.assertEqual(int(s["direct_seed"]), sample.SEED+2*i)
            self.assertEqual(int(s["joint_seed"]), sample.SEED+2*i+1)
            m = float(s["bounded_mean"])
            self.assertAlmostEqual(m/(1-m), float(s["joint_estimate"]))
            lo, hi = sample.interval(m, n)
            self.assertAlmostEqual(lo, float(s["joint_lower"]))
            self.assertAlmostEqual(hi, float(s["joint_upper"]))
            self.assertLess(lo, float(r["pair_lo"]))
            self.assertGreater(hi, float(r["pair_hi"]))
            self.assertLess(float(s["direct_mean"]), float(r["pair_lo"])/2)


if __name__ == "__main__":
    unittest.main()
