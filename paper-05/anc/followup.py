"""Post-pilot check. Retain unbinned row operators and bound within-bin freedom."""
import argparse
import math
import pilot as p
import numpy as np


def run(label, channels, width, n=16):
    ss, sp, ps, pp = [v @ p.transfers(e, n) for e, v in channels]
    known = p.top(p.direct([ss, sp, ps, pp]))
    a, b = p.single(ss+sp), p.single(pp+ps)
    base = np.block([[a, 0*a], [0*b, b]])
    d = p.top(base)
    energy, w = p.binned(channels, width)
    cap = np.minimum(w[0]+w[1], (w[2]+w[3])/p.R)
    keep = cap > 0
    _, envelope = p.floors(energy[keep], cap[keep], p.CROSS, n)
    penalty = math.exp(-width/(4*p.KT))*envelope
    slack = np.linalg.eigvalsh(p.fold(sp)-penalty)[0]
    u = p.top(base - np.kron(p.BAND, penalty))
    if slack < -p.TOL or known > u+p.TOL or u > d+p.TOL:
        raise ArithmeticError("Upper estimate failed")
    return dict(source=label, bin_meV=width, positive_frequencies=n,
                original=known, D=d, upper=u, scale_lower=1/u,
                scale_original=1/known, excess_vs_original=u/known-1,
                reduction=1-u/d, min_slack=slack)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate followup.csv")
    args = parser.parse_args()
    mod = p.source()
    results = []
    for name, kind in [("Golubov", "normalized"), ("Mitrovic", "alternate")]:
        data = mod.channels(kind)
        for width in [15, 10, 5, 1]:
            results.append(run(name, data, width))
            print(results[-1])
    p.save_or_check("followup.csv", results, args.write)
    print("Saved followup.csv." if args.write else "Reproduced followup.csv.")
