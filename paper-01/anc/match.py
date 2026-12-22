"""Read-only audit of the submitted area witnesses, Python 3.11+ standard library."""
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
import json
import re

LEAN = Path(__file__).resolve().parent
WFILE = LEAN / "witnesses.json"
G = 32768
S = 10**9 * G**2


def check(condition, label):
    if not condition:
        raise ValueError(label)


def upper(a, b, c, weight, k):
    # Cross-multiplied check using the exact upward convention in AreaInteger.
    n = len(weight)-1
    check(n > 0 and min(weight) == weight[-1] > 0, "head or tail")
    p = [2*i+1 for i in range(4*n+1)]
    w = weight + [weight[-1]] * (3*n)
    d = [S*wi//pi for wi, pi in zip(w, p, strict=True)]
    f = [0] + [S*a//(b+c*j*j) for j in range(1, 3*n+1)]
    D = 12*c*n*n
    penalty = 2*a*S*S*w[n]
    slack = []
    for i in range(n+1):
        if i:
            check(F(w[i-1], p[i-1]) + F(w[i+1], p[i+1]) >= 2*F(w[i], p[i]), "convexity")
        gain = sum((f[j]+1) * (2+d[i+j]+d[(abs(p[i]-2*j)-1)//2]) for j in range(1, 3*n+1))
        cost = 2*d[i]*sum(f[:i+1])
        diff = D*(cost + S*k*w[i] - gain) - penalty
        check(diff >= 0, ("row", i))
        slack.append((F(diff, D*S*S*w[i]), i))
    return min(slack)


def lower(y, a, b, c, limit):
    n = len(y)
    check(n == 96, "trial length")
    # Evaluate y^t K y from the two indices and the signed diagonal.
    D = lcm(*(b+c*j*j for j in range(1, 2*n)))
    f = [0] + [a*(D//(b+c*j*j)) for j in range(1, 2*n)]
    E = sum((2*i+1)*v*v for i, v in enumerate(y))
    V = sum(u*v*(f[abs(i-m)] + f[i+m+1]) for i, u in enumerate(y) for m, v in enumerate(y))
    V -= 2*sum(sum(f[:i+1])*v*v for i, v in enumerate(y))
    check(E > 0 and F(V, D*E) > limit, "lower comparison")
    return F(V, D*E)


def main():
    data = json.loads(WFILE.read_bytes())
    print("SHA256 witnesses.json", sha256(WFILE.read_bytes()).hexdigest())
    check(len(list(LEAN.glob("Area*.lean"))) == 20, "module count")
    src = (LEAN / "AreaData.lean").read_text(encoding="utf8")
    trial = (LEAN / "AreaLower.lean").read_text(encoding="utf8")
    wit = {name: (int(n), json.loads(w), int(k)) for name, n, w, k in
           re.findall(r"def (v\d+|gv) : Witness := ⟨(\d+), (\[.*?\]), (\d+)⟩", src)}
    nodes = [F(x)*G for x, _ in data["samples"]]
    check(all(x.denominator == 1 for x in nodes), "exact grid")
    nodes = [int(x) for x in nodes]
    check(len(wit) == len(nodes)+1 == 256 and nodes[0] == 0 and nodes[-1] == 16*G, "domain")
    leaves = re.findall(r"\.leaf (\d+) (\d+) v(\d+) v(\d+)", src)
    check(len(leaves) == len(nodes)-1, "panels")
    for i, (a,b,v,t) in enumerate(leaves):
        check((int(a),int(b),int(v),int(t)) == (nodes[i],nodes[i+1],i,i+1), "adjacency")
        check(int(a) < int(b), "order")
        check(max(wit["v"+v][2],wit["v"+t][2])+4*10**9*(int(b)-int(a))**2 <= 725293212*G**2, "cap")
    margins = []
    count = 0
    for i, (x, raw) in enumerate(zip(nodes, data["samples"], strict=True)):
        n, w, k = wit[f"v{i}"]
        check(n == len(w)-1 and w == raw[1] and n <= 96, ("weights",i))
        margin, row = upper(x*G, x*x, G*G, w, k)
        margins.append((margin, i, row))
        count += n+1
    margin, i, row = min(margins)
    print(len(nodes), "nodes,", len(leaves), "panels,", count, "distinct area rows")
    print("Minimum area row slack", float(margin), "node", i, "x", F(nodes[i],G), "row", row)
    n, w, k = wit["gv"]
    check(w == data["gamma_upper"] and len(w) == n+1 == 129 and k == 1318140250*G*G, "gamma weights")
    print("Minimum gamma row slack",float(upper(1,0,1,w,k)[0]))
    for name, a, b, c, limit in [("area",120557*100000,120557**2,100000**2,F("0.7252927")),
                                 ("gamma",1,0,1,F("1.3181401"))]:
        y = json.loads(re.search(r"def "+name+r"Trial : List ℕ := (\[.*?\])", trial)[1])
        check(y == data[name+"_trial"], "trial data")
        print(name, "unscaled quotient",float(lower(y,a,b,c,limit)))
    check(F("0.2308678")*F("3.14159265358979323847") < F("0.7252927"), "pi upper")
    check(F("0.725293212") < F("0.2308680")*F("3.14159265358979323846"), "pi lower")


if __name__ == "__main__":
    main()
