"""A posteriori finite two-band optimality and row-uncertainty certificates."""
import argparse
from fractions import Fraction as F

from certify import N, M, OUTPUT, render, validate
from audit import records
from bounds import Q, envelopes, mixed_square, moments, original_tail, top2, transfer, up
from head import assemble, dot, eigen, rows_bound, trial, verify_vector
from models import HERE, panels, require

FILE = HERE / "optimal.csv"
LABELS = ("panel", "T_K", "pct", "status", "min_diff_lo", "coordinate_error_hi",
          "residual_hi", "complement_hi", "low_lo", "low_hi", "high_lo", "high_hi",
          "comparison_lo", "comparison_hi", "upper_hi", "cone_step_hi")


def extreme(panel, ratio, reverse=False):
    """Feasible low/high fills for central rows and reduced pair mass."""
    require(len(panel.dos) == 2 and 0 < ratio <= 1, "Two-band ratio")
    cap = panel.capacity((0, 1))
    target = ratio*sum(panel.pairs[0, 1])
    order = range(len(cap)-1, -1, -1) if reverse else range(len(cap))
    values = [None]*len(cap)
    remainder = target
    for k in order:
        values[k] = min(cap[k], remainder)
        remainder -= values[k]
    require(sum(values) == target and all(0 <= x <= c for x, c in zip(values, cap)),
            "Extreme allocation")
    return values


def correction(matrix, delta):
    """Add the band-difference square times a diagonal, in congruent units."""
    n = len(delta)
    a = [row[:] for row in matrix]
    for j, d in enumerate(delta):
        a[j][j] += d
        a[j+n][j+n] += d
        a[j][j+n] -= d
        a[j+n][j] -= d
    return a


def deflate(low, high, gx, norm, metric):
    """Upper on the trial complement, subtracting the trial projector."""
    major = []
    for i, row in enumerate(low):
        values = []
        for j, entry in enumerate(row):
            shift = Q*gx[i]*gx[j]
            a = entry-up(shift, norm)
            b = high[i][j]-shift//norm
            values.append(b if i == j else max(-a, b))
        major.append(values)
    z = trial(major, metric)
    return rows_bound(major, z, verify_vector(z, metric))


def sqrt_bound(value):
    from math import isqrt
    return F(isqrt((Q*Q*value.numerator)//value.denominator)+1, Q)


def optimality(low_fill, high_fill, scale, *, deflation_divisor=1):
    """Verify the exact eigenvector argument of optimal.md. No eigenvalue tolerance."""
    require(type(deflation_divisor) is int and deflation_divisor >= 1, "Bad deflation divisor")
    left, right, g = low_fill
    left_hi, right_hi, metric = high_fill
    require(g == metric and len(g) % 2 == 0, "Mismatched sections")
    n = len(g)//2
    x = trial(right, g)
    gx = verify_vector(x, g)
    norm = dot(x, gx)
    # These are the trial band differences in the congruent coordinates.
    w = [x[j]-x[n+j] for j in range(n)]
    largest = max(x)
    allowance = up(largest, 10**10)
    require(min(w) > 2*allowance, "Trial difference approaches zero")
    lo, hi = [[dot(row, x) for row in a] for a in (left, right)]
    shift = dot(x, lo)//norm
    rho = F(shift, Q)
    residual2 = sum(F(max(abs(l-shift*t), abs(h-shift*t))**2, d)
                    for l, h, t, d in zip(lo, hi, gx, g, strict=True))/(Q*Q*norm)
    # R is the nonnegative difference between high and low cross blocks.
    # Dominate diag(R u/u) uniformly on the exact eigenvector box.
    delta = []
    for i in range(n):
        r_up = [right_hi[i][j+n]-left[i][j+n] for j in range(n)]
        require(min(r_up) >= 0, "Bad lag ordering")
        delta.append(up(dot(r_up, [v+2*allowance for v in w]), w[i]-2*allowance))
    high_low = correction(left_hi, delta)
    high_high = correction(right_hi, delta)
    # Subtract vv^T/divisor. Every such shift vanishes on the trial complement.
    # Use divisor 1 for the paper and 8 for the supplementary 300 K test.
    chi = deflate(high_low, high_high, gx, norm*deflation_divisor, g)
    require(chi < rho, "Complement not below trial")
    # Squared inequality, with exact rational quantities.
    require(2*norm*residual2 <= min(g)*allowance**2*(rho-chi)**2,
            "Eigenvector box not verified")
    lower, upper = eigen(left, right, g)
    high_min, high_max = eigen(left_hi, right_hi, g)
    cmp_min, cmp_max = eigen(high_low, high_high, g, deflation_divisor=deflation_divisor)
    require(upper < cmp_max and high_min <= upper and cmp_max-upper < F(1, 10**7),
            "Unexpected comparison width")
    return dict(min_diff_lo=F(min(w)-2*allowance, largest),
                coordinate_error_hi=F(allowance, largest),
                residual_hi=scale*sqrt_bound(residual2), complement_hi=scale*chi,
                low_lo=scale*lower, low_hi=scale*upper,
                high_lo=scale*high_min, high_hi=scale*high_max,
                comparison_lo=scale*cmp_min, comparison_hi=scale*cmp_max)


def solve(panel, t, reference):
    r0, c, table = transfer(panel, t, N)
    rows = [moments(table, v) for v in panel.rows]
    mixed = mixed_square(c[1], r0, N)
    old, tail = original_tail(c[1], N)
    def ceiling(head):
        return top2(head, min(mixed, old), tail, True)
    results = []
    candidates = []
    for pct in (0, 5, 10):
        scale = F(100+pct, 100)
        ratio = F(100-pct, 100+pct)
        record = dict(panel=panel.name, T_K=str(t), pct=str(pct))
        if len(panel.dos) == 2:
            def physical(reverse):
                vec = extreme(panel, ratio, reverse)
                return assemble(rows, {(0, 1): moments(table, vec)}, panel.dos)
            record.update(optimality(physical(False), physical(True), scale))
            record["upper_hi"] = scale*ceiling(record["low_hi"]/scale)
        else:
            # Three-band lower witness only. Keep the pair shapes and rescale.
            reduced = {key: moments(table, [ratio*v for v in flow])
                       for key, flow in panel.pairs.items()}
            a, b = eigen(*assemble(rows, reduced, panel.dos))
            record.update(low_lo=a*scale, low_hi=b*scale)
            if pct == 0:
                record["upper_hi"] = F(reference["sharper_hi"])
        if pct and record["low_lo"] < 1 < F(reference[f"stress{pct}_sharper_hi"]):
            candidates.append(pct)
        results.append(record)
    if candidates:
        # Only needed where the earlier stress rule and feasible witness disagree.
        _, by_pct = envelopes(panel, t, N, M, stress=(0, *candidates))
        for record in results:
            pct = int(record["pct"])
            if pct not in candidates:
                continue
            scale = F(100+pct, 100)
            larger_rows = [[(a*(100+pct)//100, up(b*(100+pct), 100))
                            for a, b in row] for row in rows]
            h = eigen(*assemble(larger_rows, by_pct[pct], panel.dos))[1]
            record["cone_step_hi"] = scale*ceiling(h/scale)
    for record in results:
        pct = int(record["pct"])
        if "upper_hi" not in record:
            record["upper_hi"] = record.get("cone_step_hi", F(reference[f"stress{pct}_sharper_hi"]))
        require(record["upper_hi"] >= record["low_lo"], "Inconsistent score bounds")
        if record["upper_hi"] < 1:
            record["status"] = "excluded"
        elif record["low_lo"] > 1:
            record["status"] = "witness"
        else:
            record["status"] = "open"
    return results


def main():
    import csv
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    args.add_argument("--focus", action="store_true")
    opt = args.parse_args()
    require(not (opt.write and opt.focus), "Cannot overwrite with subset")
    base = records(OUTPUT)
    keys = {k for k, r in base.items() if r["improved"] in ("envelope", "sharper", "alternative")}
    require(len(keys) == 33, "Unexpected population")
    if not opt.write:
        with FILE.open() as f:
            saved = {(r["panel"], int(r["T_K"]), int(r["pct"])): r for r in csv.DictReader(f)}
        require(len(saved) == 99, "Missing optimality records")
    if opt.focus:
        keys = {("Al20", 45), ("C10", 60), ("CaC6", 40)}
    out = []
    for panel in panels({k[0] for k in keys}):
        for key in sorted(k for k in keys if k[0] == panel.name):
            results = solve(panel, key[1], base[key])
            for r in results:
                if opt.write:
                    out.append({k: render(k, v) for k, v in r.items()})
                else:
                    validate(saved[(*key, int(r["pct"]))], r)
            print(*key, [r["status"] for r in results],
                  [render("cone_step_hi", r["cone_step_hi"]) for r in results
                   if "cone_step_hi" in r], flush=True)
    if opt.write:
        require(len(out) == 99, "Incomplete set")
        with FILE.open("w", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=LABELS, lineterminator="\n")
            writer.writeheader()
            writer.writerows(out)


if __name__ == "__main__":
    main()
