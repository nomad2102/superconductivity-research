"""Exact decimal reconstructions. No imports from earlier numerical studies."""
import csv
from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property
from hashlib import sha256
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
BORIDE = HERE.parent / "validation"
CALCIUM = HERE.parent / "bound-materials"
KB = F("0.08617333262145")
INPUTS = {
    BORIDE / "profiles.csv": "a9ad1e86f78973fba322c6cb547f4c677258d54e924aab01d247562628da424c",
    BORIDE / "strengths.csv": "defcba69f8e355f86bc7e67741fa0a9f20ce9389cea39b2df8a492e51b964e94",
    CALCIUM / "fig1.csv": "ea022ebed8d904a4d18349632f214ff743a2d1da9e9309bbbef1ada0e2328509",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def records(file):
    data = file.read_bytes().replace(b"\r\n", b"\n")
    require(sha256(data).hexdigest() == INPUTS[file], f"Input changed: {file.name}")
    return list(csv.DictReader(data.decode("ascii").splitlines()))


@dataclass
class Panel:
    name: str
    energy: list
    dos: list
    rows: list              # rows[i][l] = r_li
    pairs: dict             # pairs[i, j][l] = f_lij, i < j

    @cached_property
    def r0(self):
        return max(sum(row)/d for row, d in zip(self.rows, self.dos, strict=True))

    def capacity(self, pair):
        i, j = pair
        return [min(a, b) for a, b in zip(self.rows[i], self.rows[j], strict=True)]

    def low_energy(self):
        """Exact feasible two-band alternative, in ascending energy order."""
        require(len(self.dos) == 2, "Two bands required")
        mass = sum(self.pairs[0, 1])
        alt = []
        for limit in self.capacity((0, 1)):
            placed = min(limit, mass)
            alt.append(placed)
            mass -= placed
        require(mass == 0, "Infeasible allocation")
        return {(0, 1): alt}


def normalize(name, energy, dos, target, height):
    """Normalize each trace before symmetrizing the two directional flows."""
    size = len(energy)
    bands = range(len(dos))
    require(all(type(d) is int and d > 0 for d in dos), "Noninteger DOS scale")
    require(energy[0] > 0 and all(a < b for a, b in zip(energy, energy[1:])), "Energy grid")
    twice_step = [2*(energy[1] - energy[0])]
    twice_step.extend(energy[k+1] - energy[k-1] for k in range(1, size-1))
    twice_step.append(2*(energy[-1] - energy[-2]))
    directed = {}
    for i in bands:
        for j in bands:
            raw = [h*step/e for h, step, e in zip(height[i, j], twice_step, energy, strict=True)]
            require(min(raw) >= 0 and sum(raw) > 0 and target[i][j] >= 0, "Invalid trace")
            factor = dos[i]*target[i][j]/sum(raw)
            directed[i, j] = [a*factor for a in raw]
    rows = [directed[i, i][:] for i in bands]
    pairs = {}
    for i, j in combinations(bands, 2):
        values = [(a+b)/2 for a, b in zip(directed[i, j], directed[j, i], strict=True)]
        require(2*sum(values) == dos[i]*target[i][j]+dos[j]*target[j][i], "Pair total")
        pairs[i, j] = values
        for k, x in enumerate(values):
            rows[i][k] += x
            rows[j][k] += x
    return Panel(name, energy, dos, rows, pairs)


def interpolate(points, x):
    """Piecewise linear in the saved x coordinate. Constant extension at ends."""
    i = bisect_left(points, (x,))
    if i == 0:
        return points[0][1]
    if i == len(points):
        return points[-1][1]
    left, a = points[i-1]
    right, b = points[i]
    return a+(x-left)*(b-a)/(right-left)


def calcium():
    points = {k: [] for k in range(11)}
    paths = [(0, 1), (2,), (3,), (4, 5), (6,), (7,), (8,), (9,), (10,)]
    for r in records(CALCIUM / "fig1.csv"):
        k = int(r["path"])
        require(k in points and any(k in p and slot % 3 + 1 == int(r["color"])
                                   for slot, p in enumerate(paths)), "Path convention")
        points[k].append((F(r["x_pt"]), F(r["top_pt"])))
    x = [a for a, b in points[2]]
    require(len(x) == 200, "Calcium grid")
    energy = [200*(a-F("96.5359"))/(F("276.485")-F("96.5359")) for a in x]
    height = {}
    for slot, ids in enumerate(paths):
        i, j = divmod(slot, 3)
        curve = [point for k in ids for point in points[k]]
        require(all(a[0] < b[0] for a, b in zip(curve, curve[1:])), "Nonmonotone path")
        zero = F(["100.808", "143.057", "185.288"][i])
        tick = F(["72.660", "114.891", "157.122"][i])
        heights = [(zero-interpolate(curve, a))*F(2, 5)/(zero-tick) for a in x]
        height[i, j] = [min(F(3, 5), max(F(0), h)) for h in heights]
    # Displayed Table I rows used as incoming, as discussed in README.
    printed = [[301, 136, 257], [546, 239, 479], [427, 198, 367]]
    targets = [[F(v, 1000) for v in row] for row in printed]
    return normalize("CaC6", energy, [412, 104, 249], targets, height)


def panels(selected=None):
    profiles = records(BORIDE / "profiles.csv")
    for r in records(BORIDE / "strengths.csv"):
        name = r["panel"]
        if selected is not None and name not in selected:
            continue
        data = [line for line in profiles if line["panel"] == name]
        energy = [F(line["energy_meV"]) for line in data]
        require(energy == [F(2*k+1, 4) for k in range(240)], "Boride grid")
        d = [1000*F(r[key]) for key in ("Ns", "Np")]
        require(all(v.denominator == 1 for v in d), "DOS precision")
        targets = [[F(r["ss"]), F(r["sp"])], [F(r["ps"]), F(r["pp"])]]
        height = {divmod(k, 2): [F(line[key]) for line in data]
                  for k, key in enumerate(("ss", "ps", "ps", "pp"))}
        yield normalize(name, energy, list(map(int, d)), targets, height)
    if selected is None or "CaC6" in selected:
        yield calcium()
