"""Read archived studies, recheck the reported comparisons and typeset their values.

Run with -B. The default is a read-only comparison against the saved TeX.
Only --write changes files, all in the manuscript directory one level up.
"""

import argparse
import csv
import hashlib
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE
sys.path.insert(0, str(PAPER))

import pilot  # sets single-thread defaults and verifies the input data
import numpy as np


def require(test, message):
    if not test:
        raise ValueError(message)


def rows(path, *labels):
    with (PAPER / path).open(newline="", encoding="utf-8") as stream:
        return [{k: v if k in labels else float(v) for k, v in row.items()}
                for row in csv.DictReader(stream)]


def same(x, y):
    require(math.isclose(x, y, abs_tol=1e-10, rel_tol=0), f"{x} != {y}")


def table(body):
    return "".join(" & ".join(line) + r" \\" + "\n" for line in body)


def audit():
    audit_dir = PAPER / "formal"
    record = json.loads((audit_dir / "audit.json").read_text(encoding="utf-8"))
    source = (audit_dir / "PaperFive.lean").read_bytes().replace(b"\r\n", b"\n")
    digest = hashlib.sha256(source).hexdigest()
    require(digest == record["source_sha256_lf"], "Source and audit differ")
    require(digest == "0aac4104f2cd7ef4372d06079209c4b86757c4eb258d35e7867d1c2b13db4186",
            "These manuscript notes concern a different audit")
    axioms = {a for names in record["declarations"].values() for a in names}
    require(len(record["declarations"]) == 68, "Declaration count changed")
    require(axioms == {"Classical.choice", "propext", "Quot.sound"}, "Unexpected axioms")
    require("version 4.12.0," in record["toolchain"], "Unexpected Lean version")
    print("Checked archived source digest, count and axiom list. No compiler invoked.")


def support():
    """Use equality of saved quadrature nodes, with no tolerance or interpolation."""
    model = pilot.source()
    out = []
    for label, name in [("G", "normalized"), ("M", "alternate")]:
        data = model.channels(name)
        all_e = np.unique(np.concatenate([e for e, _ in data]))
        ss, sp, ps, pp = [
            np.bincount(np.searchsorted(all_e, e), weights=w, minlength=len(all_e))
            for e, w in data
        ]
        pilot.close(ps, pilot.R * sp)
        same(sp.sum(), pilot.CROSS)
        overlap = np.count_nonzero((ss > 0) & (pp > 0))
        available = np.minimum(ss + sp, (pp + ps) / pilot.R).sum()
        extra = np.minimum(ss, pp / pilot.R).sum()
        same(available, pilot.CROSS + extra)
        out.append([label, str(len(all_e)), str(overlap), f"{extra:.6f}", f"{available:.6f}"])
    return table(out)


def archived():
    pilot_rows = rows("scores.csv", "source")
    grouped = rows("followup.csv", "source")
    tails = rows("tail.csv", "source")
    validation = rows("validation/scores.csv", "panel", "choice")
    stress = rows("validation/stress.csv", "panel")
    require(list(map(len, [pilot_rows, grouped, tails, validation, stress])) ==
            [6, 8, 6, 36, 27], "Panel sizes changed")
    small = []
    for r in pilot_rows:
        require(r["original"] <= r["V"] <= r["U"] <= r["S"] <= r["D"]
                and r["V"] <= r["B"] and r["min_slack"] >= -1e-10, "Pilot order")
        same(r["excess"], r["U"] / r["V"] - 1)
        same(r["reduction"], 1 - r["U"] / r["D"])
        small.append([r["source"][0], str(int(r["bin_meV"])),
                      str(int(r["positive_frequencies"])), str(int(r["vertices"])),
                      *(f"{r[k]:.6f}" for k in ["original", "V", "U", "S", "B", "D"]),
                      f"{100*r['excess']:.4f}"])
    group = []
    for key in ["Golubov", "Mitrovic"]:
        s = [r for r in grouped if r["source"] == key]
        require([r["bin_meV"] for r in s] == [15, 10, 5, 1], "Bin widths")
        for r in s:
            require(r["original"] <= r["upper"] <= r["D"], "Grouped order")
        group.append([key[0], f"{s[0]['original']:.6f}", f"{s[0]['D']:.6f}",
                      *(f"{r['upper']:.6f}" for r in s)])
    block = []
    for r in tails:
        same(r["full_upper"], (r["finite_upper"] + r["tail_upper"] +
             math.hypot(r["finite_upper"] - r["tail_upper"], 2*r["cross_upper"])) / 2)
        same(r["tail_increment"], r["full_upper"] - r["finite_upper"])
        require(r["feasible_lower"] <= r["full_upper"], "Tail order")
        block.append([r["source"][0], str(int(r["N"])),
                      *(f"{r[k]:.7f}" for k in ["feasible_lower", "finite_upper",
                                                "tail_increment", "full_upper"]),
                      f"{100*r['relative_gap']:.3f}"])
    panel = []
    variants = {(r["panel"], r["choice"], r["slices"]): r for r in validation}
    spread, step = [], []
    for name in ["Al0", "Al10", "Al20", "Al30", "C0", "C05", "C10", "C12.5", "CaC6"]:
        r = variants[name, "mean", 2048]
        require(r["N"] == 64 and r["known"] <= r["head_upper"] <= r["D"]
                and r["known"] <= r["feasible"] <= r["upper"], "Panel order")
        same(r["reduction"], 1 - r["head_upper"] / r["D"])
        same(r["excess"], r["upper"] / r["feasible"] - 1)
        step.append(variants[name, "mean", 512]["upper"] - r["upper"])
        ends = [variants[name, key, 2048]["upper"] for key in ("upper", "lower")]
        spread.append(abs(ends[0] - ends[1]) / r["upper"])
        label = (r"CaC$_6$" if name == "CaC6" else
                 name.replace("Al", "Al ").replace("C05", "C5").replace("C", "C "))
        panel.append([label, f"{r['D']:.6f}", f"{r['head_upper']:.6f}",
                      f"{100*r['reduction']:.2f}", f"{r['feasible']:.6f}",
                      f"{r['upper']:.6f}", f"{100*r['excess']:.3f}"])
    require(min(step) >= -1e-10, "Nonmonotone grid refinement")
    print("Max time refinement difference and relative direction spread", max(step), max(spread))
    ratio = variants["C0", "mean", 2048]["feasible"] / variants["Al0", "mean", 2048]["feasible"]
    print("Undoped witness ratio minus one", ratio - 1)
    for delta in [0.05, 0.1]:
        worst = max((r for r in stress if r["delta"] == delta), key=lambda r: r["full_upper"])
        print("Stress maximum", delta, worst["panel"], worst["full_upper"])
    return {"pilot-rows.tex": table(small), "group-rows.tex": table(group),
            "tail-rows.tex": table(block), "panel-rows.tex": table(panel)}


def decisions():
    coarse = rows("decisions/scan.csv", "panel")
    retest = rows("decisions/refined.csv", "panel")
    fine = rows("decisions/full.csv", "panel")
    require((len(coarse), len(retest), len(fine)) == (270, 30, 270), "Scan sizes")
    panels = ["Al0", "Al10", "Al20", "Al30", "C0", "C05", "C10", "C12.5", "CaC6"]
    temperatures = [*range(10, 151, 5), 300]
    keys = {(p, t) for p in panels for t in temperatures}

    def key(r):
        return (r["panel"], r["T_K"])

    def extra(data):
        return {key(r) for r in data if r["U"] < 1 <= r["D"]}

    for data, n, m, base, upper, strict in [(coarse, 64, 1024, 162, 192, 28),
                                             (fine, 128, 2048, 164, 194, 30)]:
        require({key(r) for r in data} == keys, "Temperature coverage")
        for r in data:
            require((r["N"], r["slices"]) == (n, m), "Wrong resolution")
            require(r["feasible"] <= r["U"] + 1e-10 and r["U"] <= r["S"] + 1e-10
                    and r["S"] <= r["D"] + 1e-10, "Scan order")
            require((r["S"] < 1) == (r["D"] < 1), "Baselines differ")
        require(sum(r["D"] < 1 for r in data) == base, "Baseline count")
        require(sum(r["U"] < 1 for r in data) == upper, "Envelope count")
        for field in ["head_S", "head_D"]:
            require(sum(r["U"] < 1 <= r[field] for r in data) == strict, "Head count")
    require({key(r) for r in retest} == extra(coarse), "Retest selection")
    require(extra(coarse) - extra(fine) == {("Al20", 65), ("Al30", 45)}, "Lost cases")
    print("Additional refined cases", sorted(extra(fine) - extra(coarse)))
    by_key = {key(r): r for r in fine}
    for r in retest:
        for field, value in by_key[key(r)].items():
            if field != "panel":
                same(value, r[field])
    require([sum(r[field] < 1 for r in retest) for field in ["stress_5", "stress_10"]]
            == [22, 10], "Stress counts")
    require(sum(r["feasible"] >= 1 for r in fine) == 73, "Feasible count")
    result = []
    for panel in panels:
        data = sorted((r for r in fine if r["panel"] == panel), key=lambda r: r["T_K"])
        stages = [sum(r["D"] < 1 for r in data), sum(r["U"] < 1 for r in data),
                  sum(r["feasible"] >= 1 for r in data),
                  sum(r["feasible"] < 1 <= r["U"] for r in data)]
        label = (r"CaC$_6$" if panel == "CaC6" else
                 panel.replace("Al", "Al ").replace("C05", "C5").replace("C", "C "))
        changed = [str(int(r["T_K"])) for r in data if r["U"] < 1 <= r["D"]]
        result.append([label, *map(str, stages), ", ".join(changed) or "---"])
    return table(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the six TeX table bodies")
    args = parser.parse_args()
    audit()
    data = {"support-rows.tex": support(), **archived(), "decision-rows.tex": decisions()}
    for name, content in data.items():
        path = HERE.parent / name
        if args.write:
            path.write_text(content, encoding="ascii", newline="\n")
        require(path.read_text(encoding="ascii") == content, f"Check {name}")
    print("Six table bodies match the archived data and support calculation.")


if __name__ == "__main__":
    main()
