"""Standalone strict lower test for the C10 60 K, 10% cone step comparison."""
from fractions import Fraction as F

from certify import N, M, render
from bounds import envelopes, moments, transfer, up
from head import assemble, eigen
from models import panels, require


def main():
    panel = next(panels({"C10"}))
    _, _, table = transfer(panel, 60, N)
    rows = [moments(table, v) for v in panel.rows]
    raised = [[(a*11//10, up(b*11, 10)) for a, b in row] for row in rows]
    _, step = envelopes(panel, 60, N, M, stress=(0, 10))
    bottom, top = eigen(*assemble(raised, step[10], panel.dos))
    require(bottom > F("1.00115"), "Expected strict lower bound")
    print("C10 60 K 10% cone step head", render("head_lo", bottom), render("head_hi", top))


if __name__ == "__main__":
    main()
