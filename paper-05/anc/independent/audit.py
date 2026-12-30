"""Check classifications and published numbers after certificate generation."""
import csv
from collections import Counter
from fractions import Fraction as F

from certify import EXTRA_RETEST, FIELDS, N, M, OUTPUT, TEMPERATURES
from models import HERE, require


def records(file):
    with file.open() as fp:
        records = list(csv.DictReader(fp))
    lookup = {(r["panel"], int(r["T_K"])): r for r in records}
    require(len(records) == len(lookup), "Duplicate key")
    return lookup


def audit(verbose=True):
    archive = records(OUTPUT)
    study = HERE.parent / "decisions"
    old = records(study / "full.csv")
    retest = records(study / "refined.csv")
    require(len(archive) == len(old) == 270 and len(retest) == 30, "Grid size")
    names = {k[0] for k in archive}
    require(len(names) == 9 and set(old) == set(archive) ==
            {(name, t) for name in names for t in TEMPERATURES}, "Sample keys")
    labels = Counter()
    stress = []
    mapping = {"D_head": "head_D", "D": "D", "W": "feasible",
               "S_head": "head_S", "S": "S", "U_head": "head_U", "U": "U"}
    difference = F(0)
    for key, r in archive.items():
        require(tuple(r) == tuple(FIELDS), "Column mismatch")
        source = old[key]
        require((int(source["N"]), int(source["slices"])) == (N, M), "Resolution")
        def num(label):
            return F(r[label])

        for k, old_col in mapping.items():
            if r[k+"_lo"]:
                diff = num(k+"_lo") - F(source[old_col])
                width = num(k+"_hi") - num(k+"_lo")
                require(0 <= width < F(1, 10**8), "Interval width")
                difference = max(difference, diff, -diff-width)
        if key in retest:
            for pct in ("5", "10"):
                v = F(retest[key]["stress_"+pct])
                difference = max(difference, num("stress"+pct+"_lo")-v,
                                 v-num("stress"+pct+"_hi"))
        if num("D_hi") < 1:
            initial = final = "baseline"
        elif num("W_lo") > 1:
            initial = final = "witness"
        else:
            require(num("S_head_lo") > 1 and num("W_hi") < 1, "Head tests")
            if num("U_hi") < 1:
                initial = final = "envelope"
                require(num("sharper_hi") < 1, "Expected sharper tail")
            else:
                require(num("U_lo") > 1, "Earlier unresolved case")
                initial = "open"
                if num("sharper_hi") < 1:
                    final = "sharper"
                else:
                    require(num("alternative_lo") > 1, "Alternative missing")
                    final = "alternative"
        require((initial, final) == (r["original"], r["improved"]), "Category mismatch")
        labels[final] += 1
        if r["stress5_hi"]:
            stress.append(key)
            for pct in ("5", "10"):
                s = "stress"+pct
                require(num(s+"_hi") < 1 or num(s+"_lo") > 1, "Uncertain stress")
                require(num(s+"_sharper_hi") <= num(s+"_hi"), "Stress comparison")
        require((F(source["D"]) < 1) == (F(source["S"]) < 1) == (initial == "baseline")
                and (F(source["feasible"]) > 1) == (initial == "witness")
                and (F(source["U"]) < 1) == (initial in ("baseline", "envelope")),
                f"Study classification differs: {key}")
    require(difference < F(1, 10**10), "Published estimate outside tolerance")
    gains = {key for key, row in archive.items() if row["improved"] in ("envelope", "sharper")}
    require(set(stress) == gains | EXTRA_RETEST | {("Al20", 45)}, "Stress subset")
    require(labels == {"baseline": 164, "witness": 73, "envelope": 30,
                       "sharper": 2, "alternative": 1}, "Classification totals")
    if verbose:
        print("Archive category counts", dict(labels))
        print("Largest discrepancy beyond displayed certificate intervals", float(difference))
        for label, keys in (("Original retest", retest), ("All additional exclusions", gains)):
            print(label, len(keys))
            for suffix in ("_hi", "_sharper_hi"):
                print(suffix, "below one at 5%, 10%",
                      [sum(F(archive[k]["stress"+pct+suffix]) < 1 for k in keys)
                       for pct in ("5", "10")])
        for name in sorted(names):
            keys = sorted(t for panel, t in gains if panel == name)
            print(name, keys)
    return labels


if __name__ == "__main__":
    audit()
