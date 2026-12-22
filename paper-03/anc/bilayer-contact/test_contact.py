"""Independent interleaved-basis diagonalization and the printed certificate."""

import csv
from fractions import Fraction
from itertools import product
import math
import unittest

import numpy as np
import contact


def independent():
    """Use eight modes in site-major order and sum over the four tilted fields."""
    d, g, z = .05, 10., .056
    lam = math.acosh(math.exp(d*g/2))
    sectors = {}
    for m in range(256):
        key = (m & 0x55).bit_count(), (m & 0xaa).bit_count()
        sectors.setdefault(key, []).append(m)
    roots, vectors = {t: {} for t in (-z, 0., z)}, {}
    for key, basis in sectors.items():
        generator = np.zeros((len(basis), len(basis)))
        for j, m in enumerate(basis):
            for i in range(8):
                k = (i+2) % 8
                if (m >> i & 1) == (m >> k & 1):
                    continue
                target = m ^ (1 << i) ^ (1 << k)
                between = sum(m >> b & 1 for b in range(min(i, k)+1, max(i, k)))
                generator[basis.index(target), j] = (-1)**between
        eig, v = np.linalg.eigh(generator)
        kinetic = (v*np.exp(d*eig)) @ v.T
        for t in roots:
            onsite = []
            for m in basis:
                a, b = (m & 3).bit_count(), (m & 12).bit_count()
                weight = sum(math.exp(-d*g + lam*(s*(a-1)+r*(b-1)) + t*(s+r))
                             for s, r in product((-1, 1), repeat=2))/4
                onsite.append(math.sqrt(weight))
            eig, v = np.linalg.eigh(kinetic * np.outer(onsite, onsite))
            roots[t][key] = math.log(eig[-1])
            if not t:
                vectors[key] = v[:, -1]

    low, high = (1, 1), (2, 2)
    nu = (roots[0][low]-roots[0][high])/(2*d)
    for block in roots.values():
        for key in block:
            block[key] += d*nu*sum(key)
    star = max(roots[0].values())
    runner = max(x for n, x in roots[0].items() if n not in (low, high))
    # In this basis adjacent modes of a pair give annihilation sign +1.
    overlap = 0.
    for j, m in enumerate(sectors[high]):
        for mask in (3, 12):
            if m & mask == mask:
                i = sectors[low].index(m ^ mask)
                overlap += vectors[low][i] * vectors[high][j]/math.sqrt(2.)
    j0 = max(roots[z][n]+roots[-z][n] for n in sectors)-2*star

    def pair(t):
        return max(roots[-t][u, v]+roots[t][u-1, v-1]
                   for u, v in sectors if min(u, v) > 0)

    j1 = pair(z)-pair(0)
    return dict(nu_star=nu, other_sector_gap=(star-runner)/d,
                overlap_squared=overlap**2, P_limit=overlap**2/2,
                J0=j0, J1=j1, draw_rate=-(j0+j1)/(2*d))


class ContactTests(unittest.TestCase):
    def test_site_major_diagonalization(self):
        measured = independent()
        with (contact.HERE / "certificates.csv").open(encoding="utf-8") as file:
            for row in csv.DictReader(file):
                lo, hi = Fraction(row["lower"]), Fraction(row["upper"])
                self.assertLessEqual(lo, hi)
                self.assertLessEqual(hi-lo, Fraction(2, 10**14))
                expected = measured.pop(row["quantity"])
                self.assertAlmostEqual(expected, float(lo), delta=2e-12)
        self.assertFalse(measured)

    def test_certificate(self):
        with (contact.HERE / "certificates.csv").open(encoding="utf-8") as file:
            rows = csv.reader(file)
            self.assertEqual(next(rows), ["quantity", "lower", "upper"])
            self.assertEqual([tuple(r) for r in rows], list(contact.rows()))


if __name__ == "__main__":
    unittest.main()
