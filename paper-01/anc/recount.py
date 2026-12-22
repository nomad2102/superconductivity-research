"""Recount the exclusions in the manuscript from per-group rational bounds."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json


def check(ok, *why):
    if not ok:
        raise ValueError(why)


def mixed(pairs, area, moment):
    return sum(min(a * area, q * moment) if a is not None else q * moment
               for a, q in pairs)


temps = [5, 10, 20, 50, 100, 300]
tally, totals = Counter(), Counter()
seen, lost, changed = set(), [], []
data = json.loads(Path(__file__).with_name("caps.json").read_text(encoding="ascii"))
for source, key, mode, groups in data:
    identity = (source, key, mode)
    check(identity not in seen, identity)
    seen.add(identity)
    hold = source == 'reserved'
    check(mode in (('R', 'R_ell', 'W_H') if hold else ('full', 'R', 'WH', 'floor', 'ends')))
    check(len(groups) == (10 if mode == 'full' else 9))
    pairs = [(None if a is None else F(a), F(q)) for a, q in groups]
    check(all((a is None or a >= 0) and q >= 0 for a, q in pairs))
    check([i for i, (a, q) in enumerate(pairs) if a is None] == ([8] if mode in ('R','ends') else []))
    totals[source, mode] += 1
    for t in temps:
        area = F("0.2308680") / t
        moment = (F("0.1827263") / t) ** 2
        new = mixed(pairs, area, moment) < 1
        check(new == (mixed(pairs, F("0.2309") / t, moment) < 1), identity, t)
        if hold:
            s = 2 * F("3.14159") * t
            old = mixed(pairs, 2 / s, 14 / (9 * s**2)) < 1
            if old != new:
                changed.append((key, mode, t, new))
            tally[mode, 'old'] += old
            tally[mode, 'new'] += new
        else:
            if new and mixed(pairs, F("0.231") / t, moment) >= 1:
                lost.append((key, mode, t))
            tally[t, mode, 'mixed'] += new
            tally[t, mode, 'moment'] += sum(q for a, q in pairs) * moment < 1
            if mode not in ('R', 'ends'):
                tally[t, mode, 'area'] += sum(a for a, q in pairs) * area < 1

expected = {('reserved', k):5 for k in ('R', 'R_ell', 'W_H')}
for src, n in [('JARVIS',350), ('Bercx-EPW',12), ('Bercx-BaB2',7)]:
    expected.update({(src, k):n for k in ('full','R','WH','floor','ends')})
check(totals == expected, totals)
target = [[0,0,11,23,0,0], [0,2,111,123,1,25], [19,90,275,285,22,154],
          [282,335,358,358,280,340], [365,368,369,369,354,359], [369]*6]
print("K    R-moment  R-mixed  floor  mass  ends-moment  ends-mixed")
for t, row in zip(temps, target):
    actual = [tally[t,k,r] for k,r in [('R','moment'),('R','mixed'),('floor','mixed'),
              ('WH','mixed'),('ends','moment'),('ends','mixed')]]
    check(actual == row, actual, t)
    check(actual[2] == tally[t,'floor','area'], t)
    print(t, *actual)
check(tally[20,'full','area'] == 288)
check(lost == [('JVASP-79946', 'ends', 20)], lost)
check(changed == [('C8Cs','W_H',100,True)], changed)
for k, counts in zip(('R','R_ell','W_H'), [(17,17),(17,17),(12,13)]):
    check((tally[k,'old'],tally[k,'new']) == counts, k)
    print("Reserved", k, "earlier/current", *counts)
print("0.2309 at fixed moment factor changed 0 of 11070 development and 0 of 90 reserved comparisons.")
print("0.231 lost in development", lost)
print("Changes relative to earlier reserved rule", changed)
