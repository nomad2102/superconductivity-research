"""Aggregate model cases. Rows from a material share inputs and are correlated."""
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
METHODS = ("static","absolute","unweighted","dynamic","one_step","two_step",
           "signed_basic","signed_residual","either","any_simple")


def table(file):
    with (HERE/file).open() as fp:
        return list(csv.DictReader(fp))


def series(label):
    if label=="CaC6-figure":
        return "CaC6-figure"
    if label.startswith("CaC6-E"):
        return "CaC6-energy"
    return "isotropic"


def summarize(rows):
    for group in ("isotropic","CaC6-figure","CaC6-energy","all"):
        for n in ("32","64","all"):
            block = [r for r in rows if (n=="all" or r["N"]==n)
                     and (group=="all" or series(r["label"])==group)]
            result = dict(series=group,N=n,cases=len(block))
            for value in ("zero","nonzero","mixed","unresolved"):
                result[value] = sum(r["state"]==value for r in block)
            for k in METHODS:
                result[k] = sum(r[k]=="True" for r in block)
            result.update(
                exclusions_not_zero=sum((r["either"]=="True" or r["any_simple"]=="True")
                    and r["state"]!="zero" for r in block),
                only_stronger=sum(r["either"]=="True" and r["any_simple"]=="False" for r in block),
                only_simple=sum(r["either"]=="False" and r["any_simple"]=="True" for r in block),
                dynamic_gain_vs_absolute=sum(r["dynamic"]=="True" and r["absolute"]=="False" for r in block),
                residual_gain_vs_two=sum(r["signed_residual"]=="True" and r["two_step"]=="False" for r in block),
                residual_gain_vs_basic=sum(r["signed_residual"]=="True" and r["signed_basic"]=="False" for r in block),
                residual_issues=sum(bool(r["signed_reason"]) for r in block))
            yield result


if __name__=="__main__":
    data = table("results.csv")
    out = list(summarize(data))
    with (HERE/"summary.csv").open("w",newline="") as fp:
        writer = csv.DictWriter(fp,fieldnames=out[0],lineterminator="\n")
        writer.writeheader()
        writer.writerows(out)
    print((HERE/"summary.csv").read_text())
    for col in ("direct_1_meV","direct_10_meV","kernel_error","seed_difference_meV"):
        print(col,max(float(r[col]) for r in data))
    for r in data:
        if r["label"]=="Pb" and r["N"]=="64":
            print(r["T_K"],r["state"],r["max_1_meV"],*[k for k in METHODS if r[k]=="True"])
