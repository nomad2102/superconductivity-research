"""Certify the 270 classifications, skipping terms implied by the comparison."""
import argparse
import csv
import os
from collections import Counter
from fractions import Fraction as F

for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"

from bounds import envelopes, mixed_square, moments, original_tail, top2, transfer, up
from head import assemble, eigen, free
from models import HERE, panels, require

N, M = 128, 2048
TEMPERATURES = (*range(10, 151, 5), 300)
FOCUS = {("Al20", 45), ("C12.5", 40), ("CaC6", 35), ("CaC6", 40), ("C10", 50)}
# Two original retest cases whose baselines dropped below one in the finer scan.
EXTRA_RETEST = {("Al20", 65), ("Al30", 45)}
OUTPUT = HERE / "certificates.csv"
LABELS = ["D_head", "D", "W", "S_head", "S", "U_head", "U", "alternative",
          "stress5", "stress10"]
FIELDS = (["panel", "T_K", "original", "improved"] +
          [f"{k}_{side}" for k in LABELS for side in ("lo", "hi")] +
          ["mixed2_hi", "sharper_hi", "stress5_sharper_hi", "stress10_sharper_hi"])


def tail_apply(head, c):
    return tuple(top2(h, *original_tail(v, N), upper)
                 for h, v, upper in zip(head, c, (False, True), strict=True))


def solve(panel, t):
    """Select all tests by certified comparisons, without reading any score files."""
    name = panel.name
    selected = (name, t) in EXTRA_RETEST
    r0, c, table = transfer(panel, t, N)
    rows = [moments(table, v) for v in panel.rows]
    result = {"panel": name, "T_K": str(t)}
    d = free(rows, panel.dos)
    result["D_head"], result["D"] = d, tail_apply(d, c)
    if result["D"][1] < 1:
        result.update(original="baseline", improved="baseline")
        if not selected:
            return result

    def head(pairs, pct=0):
        return eigen(*assemble(rows, pairs, panel.dos, pct))

    def assigned(assignment):
        return head({pair: moments(table, v) for pair, v in assignment.items()})

    result["W"] = assigned(panel.pairs)
    if result["W"][0] > 1:
        result.update(original="witness", improved="witness")
        return result
    require(result["W"][1] < 1, "Uncertain witness")
    scalar, variable = envelopes(panel, t, N, M, stress=(0, 5, 10))
    s = head(scalar)
    result["S_head"], result["S"] = s, tail_apply(s, c)
    require(selected or s[0] > 1, "Baseline not resolved on the head")
    for pct in (0, 5, 10):
        scale = F(100+pct, 100)
        h = head(variable[pct], pct)
        ceiling = tail_apply(h, tuple(scale*x for x in c))
        cmax = c[1]*scale
        mixed = mixed_square(cmax, scale*r0, N)
        old_mixed, tail = original_tail(cmax, N)
        sharper = top2(h[1], min(mixed, old_mixed), tail, True)
        if pct == 0:
            result.update(U_head=h, U=ceiling, mixed2_hi=mixed, sharper_hi=sharper)
        else:
            label = "stress"+str(pct)
            result[label] = ceiling
            result[label+"_sharper_hi"] = sharper
    if selected:
        require(result["U"][1] < 1 and result["S"][1] < 1, "Lost retest")
        return result
    if result["U"][1] < 1:
        result.update(original="envelope", improved="envelope")
        return result
    require(result["U"][0] > 1, "Uncertain original ceiling")
    result.update(original="open")
    if result["sharper_hi"] < 1:
        result.update(improved="sharper")
    else:
        result["alternative"] = assigned(panel.low_energy())
        require(result["alternative"][0] > 1, "Unresolved threshold")
        result.update(improved="alternative")
    return result


def flat(data):
    for key, value in data.items():
        if key in LABELS:
            yield key+"_lo", value[0]
            yield key+"_hi", value[1]
        else:
            yield key, value


def render(key, value):
    if isinstance(value, str):
        return value
    # One extra unit of guard space allows independent choices of trial vector.
    scale = 10**10
    q = scale*value
    v = up(q.numerator, q.denominator)+1 if key.endswith("_hi") else q.numerator//q.denominator-1
    require(v >= 0, "Unsupported negative display")
    return f"{v//scale}.{v%scale:010d}"


def validate(record, current):
    require(set(k for k, v in record.items() if v) == set(current), "Changed fields")
    for key, value in current.items():
        if isinstance(value, str):
            ok = value == record[key]
        else:
            difference = F(record[key])-value
            if key.endswith("_lo"):
                difference = -difference
            ok = 0 <= difference < F(1, 10**8)
        require(ok, f"Bounds changed: {record['panel']} {record['T_K']} {key}")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--write", action="store_true", help="Regenerate all certificate records")
    arg.add_argument("--focus", action="store_true", help="Check five near-threshold examples")
    opts = arg.parse_args()
    require(not (opts.write and opts.focus), "Cannot overwrite with a subset")
    if not opts.write:
        with OUTPUT.open() as file:
            saved = list(csv.DictReader(file))
        index = {(v["panel"], int(v["T_K"])): v for v in saved}
        require(len(saved) == len(index) == 270, "Incomplete archive")
    summary, refined, rows = Counter(), Counter(), []
    for panel in panels({name for name, t in FOCUS} if opts.focus else None):
        for t in TEMPERATURES:
            key = panel.name, t
            if opts.focus and key not in FOCUS:
                continue
            result = solve(panel, t)
            record = dict(flat(result))
            if opts.write:
                rows.append({k: render(k, v) for k, v in record.items()})
            else:
                validate(index[key], record)
            summary[result["original"]] += 1
            refined[result["improved"]] += 1
            if opts.focus or result["original"] in ("open", "envelope"):
                print(panel.name, t, result["improved"], "upper",
                      render("sharper_hi", result["sharper_hi"]), flush=True)
        print(panel.name, dict(summary), dict(refined), flush=True)
    if opts.write:
        require(len(rows) == 270, "Missing tests")
        with OUTPUT.open("w", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=FIELDS, lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)


if __name__ == "__main__":
    main()
