"""Export the finite coefficients, centers and integer row budgets for PanelData.

Run with Python 3.10+ and NumPy.  The default compares to the existing Lean
source.  --write regenerates it.  This file computes the dense products outside
Lean.  The theorem in PanelData checks the resulting finite inequalities.
"""
from pathlib import Path
from math import isqrt, lcm
import csv
import hashlib
import json
import re
import sys
import numpy as np

root = Path(__file__).resolve().parent
src = root / 'panel' if (root/'panel').is_dir() else root.parent / 'panel'
dest = root / 'PanelData.lean'
S, P = 10**12, 10**15
names = ['AlV3', 'CRu3Ta', 'Ga', 'Nb', 'Nb3Sn', 'NbSe2', 'Pb',
         'Ru', 'RuSbZr', 'Sn', 'V', 'CaC6-figure', 'CaC6-E10',
         'CaC6-E50', 'CaC6-E170']

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def read_table(name):
    with (src / name).open() as f:
        rows = list(csv.DictReader(f))
    data = {(r['label'], int(r['T_K']), int(r['N'])): r for r in rows}
    require(len(data) == len(rows), 'duplicate record')
    return data

def pack(widths, values):
    total, shift = 0, 0
    for w, v in zip(widths, values, strict=True):
        require(isinstance(v, int) and 0 <= v < 1 << w, ('out of range', w, v))
        total += v << shift
        shift += w
    return hex(total)

def show(xs):
    return '[\n    ' + ',\n    '.join(xs) + ']'

def signed(A, B, d, w, R, report, forecast, bridge):
    m = len(d)
    require(R.shape == (m, m) and np.count_nonzero(np.tril(R, -1)) == 0
            and min(abs(np.diag(R))) > 0, 'triangular certificate')
    D = d*S+B.sum(axis=1)
    balanceL = B.T@w
    balanceR = w*D
    balanceLoss = 2*(m*w+sum(w))
    V = np.diag(balanceR)-w[:, None]*A
    Y = R.T@((V+V.T)@R)
    require(np.array_equal(Y, Y.T), 'asymmetric congruence')
    twice = 2*np.diag(Y)
    rowsum = abs(Y).sum(axis=1)
    u = abs(R).sum(axis=1)
    loss = abs(R).T@(4*m*w*u+3*(w*sum(u)+sum(w*u)))
    radius = min(B.min()//2, min((balanceR-balanceL)//balanceLoss),
                 min((twice-rowsum-1)//loss))
    require(radius == int(report['signed_units']) and radius >= 1, 'signed radius')
    require(min(balanceR-balanceL) == int(bridge['balance_min']) and
            min(twice-rowsum) == int(bridge['dominance_min']) and
            m == int(bridge['dimension']), 'bridge')
    rows = show(pack([64,64,32,128,128,96], values) for values in
                zip(balanceL, balanceR, balanceLoss, twice, rowsum, loss))
    weighted = bool(report['weighted_units'])
    require(weighted == (forecast['dynamic'] < 1), 'clipped flag')
    cr, clips = 0, '[]'
    if weighted:
        v = np.array(forecast['witness'], dtype=object)
        require(len(v) == m and min(v) > 0, 'clipped weight')
        L = lcm(*d.tolist())
        x, y = np.outer(d, v), np.outer(v, d)
        cost = np.maximum(abs(A)*x-B*y, 0)@(L//d)
        cap = S*L*v*d
        penalty = (3*x+2*y)@(L//d)
        cr = min(B.min()//2, min((cap-cost-1)//penalty))
        require(cr == int(report['weighted_units']) and cr >= 1, 'clipped radius')
        clips = show(pack([64,320,320,288], values) for values in
                     zip(v, cost, cap, penalty))
    return f'.zero {radius} {rows} {cr} {clips}'

def nonzero(A, B, d, X, Y, report):
    m = len(d)
    require(X.shape == (m,) and Y.shape == (m,m), 'inverse witness')
    D = int(report['radius_inverse'])
    units = int(report['coefficient_units'])
    require(units == 1 and B.min() >= 2, 'coefficient uncertainty')
    T = np.array([isqrt(P**4//(P**2+x*x)) for x in X], dtype=object)
    V = abs(X)
    a, b = abs(A).sum(axis=1), B.sum(axis=1)
    Z = d*S*P+B@T
    F = X*Z-A@(X*T)
    e = V*b+abs(A)@V+m*(2*V+3*P)*P
    H = abs(Y@F)+abs(Y)@e
    K = (np.diag(Z*P**4)-(A*P**2+X[:,None]*B*X)*T**3)//(S*P**4)
    E = b*P**2+3*(V*(B@V)+a*P**2)+m*S*P**2+m*(5*P+2*V)*P**2
    G = abs(np.diag(np.full(m,P**2,dtype=object))-Y@K).sum(axis=1)
    Q = G*S*P**2+abs(Y)@E
    L = (2*P+3*V)*(b+2*m)+3*P*(a+3*m)
    U = abs(Y)@L
    lhs = max(D*D*P*H+D*Q+P*P*U)
    rhs = D*S*P**4
    require(lhs == int(report['left']) and rhs == int(report['right'])
            and max(V) == int(report['center_max_scaled']) and lhs < rhs, 'radii')
    rows = show(pack([1,63,64,224,256,192], values) for values in
                zip([int(x < 0) for x in X], V, T, H, Q, U))
    return f'.root {D} {max(V)} {lhs} {rows}'

def export():
    raw = (src/'forecasts.json').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == (src/'seal.sha256').read_text().split()[0],
            'forecast digest')
    doc = json.loads(raw)
    require(hashlib.sha256((src/'coefficients.npz').read_bytes()).hexdigest()
            == doc['coefficients'], 'coefficients digest')
    fcasts = {(r['label'],r['T'],r['N']):r for r in doc['forecasts']}
    robust = read_table('robust.csv')
    bridge = read_table('bridge.csv')
    positive = read_table('existence.csv')
    observed = read_table('results.csv')
    keys = [(name,t,n) for name in names for n in [32,64] for t in [2,4,8,16,32,64,128]]
    require(len(fcasts)==len(doc['forecasts'])==210 and
            set(fcasts)==set(observed)==set(keys)==set(robust)|set(positive) and
            set(robust)==set(bridge) and not set(robust)&set(positive), 'partition')
    chunks = []
    with np.load(src/'coefficients.npz') as coeff, np.load(src/'congruences.npz') as congr, \
            np.load(src/'existence.npz') as exist:
        require(len(coeff.files)==210 and len(congr.files)==110 and len(exist.files)==200,
                'archive sizes')
        for key in keys:
            name, t, n = key
            k = f'{name}_{t}_{n}'
            bands = 3 if name.startswith('CaC6-') else 1
            p = coeff[k]
            require(p.shape==(2*n+1,bands,bands) and p.dtype.kind=='i', 'block shape')
            p = p.astype(object)
            streams = show(pack([48]*(2*n+1), p[:,a,b])
                           for a in range(bands) for b in range(bands))
            i,a = np.divmod(np.arange(n*bands),bands)
            near = p[abs(i[:,None]-i),a[:,None],a]
            far = p[i[:,None]+i+1,a[:,None],a]
            A, B = near+far-p[-1,a[:,None],a], near-far
            d = (2*i+1).astype(object)
            require(min((p[:-2]-p[1:-1]).flat) >= 2, 'lag monotonicity')
            fc = fcasts[key]
            require((key in robust) == fc['basic'] == fc['signed']['excluded']
                    == (observed[key]['state']=='zero'), 'classification')
            if key in robust:
                w = np.array(([1] if bands==1 else [412,104,249])*n,dtype=object)
                proof = signed(A,B,d,w,congr[k].astype(object),robust[key],fc,bridge[key])
            else:
                proof = nonzero(A,B,d,exist[k+'_x'].astype(object),
                                exist[k+'_y'].astype(object),positive[key])
            chunks.append((name, t, n, streams, proof))
            if len(chunks)%14==0:
                print('Exported',name,flush=True)
    return chunks

def render(data):
    output = ["""import PanelNumbers

/- Generated by panel4generate.py from the Paper 4 panel. The coefficient
   streams and each integer budget field are decoded in PanelNumbers. -/
namespace Gap.Panel
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem checkedCons {c : Case} {cs : List Case}
    (h : c.valid = true) (t : cs.all Case.valid = true) :
    (c :: cs).all Case.valid = true := by
  simp only [List.all_cons,h,t,Bool.and_self]
"""]
    blocks = []
    for idx,(name,t,n,streams,proof) in enumerate(data):
        k = names.index(name)
        i = f'{idx:03}'
        output.append(f"""-- {name}, {t} K, N={n}
def c{i} : Case := ⟨{k}, {t}, {n}, {streams},
  {proof}⟩
def test{i} := c{i}.valid
panel_refl check{i} : test{i}
""")
        if idx % 14 == 13:
            ids = [f'{j:03}' for j in range(idx-13,idx+1)]
            samples = ','.join('c'+j for j in ids)
            term = 'rfl'
            for j in reversed(ids):
                term = f'checkedCons (c := c{j}) check{j} ({term})'
            output.append(f"""def group{k} := [{samples}]
theorem group{k}_checked : group{k}.all Case.valid = true :=
  {term}
""")
            blocks.append(f'group{k}')
    output.append('def panel : List Case :=\n  ' + ' ++ '.join(blocks))
    output.append("""
theorem checked : ∀ c ∈ panel, c.valid = true := by
  apply List.all_eq_true.mp
  simp only [panel,List.all_append,Bool.and_self,
    """ + ', '.join(g + '_checked' for g in blocks) + """]

theorem coverage : panel.map Case.key = grid := by decide
theorem complete : totals panel = (210,110,100,90) := by decide
theorem archive : totals (panel.filter (fun c => decide (c.model < 11))) =
    (154,88,66,74) := by decide
theorem figure : totals (panel.filter (fun c => decide (c.model = 11))) =
    (14,6,8,6) := by decide
theorem sensitivity : totals (panel.filter (fun c => decide (12 ≤ c.model))) =
    (42,16,26,10) := by decide
theorem by_cutoff :
    (panel.filter (fun c => c.zero && decide (c.cutoff = 32))).length = 55 ∧
    (panel.filter (fun c => c.zero && decide (c.cutoff = 64))).length = 55 := by decide

def zeroPairs (n : Nat) :=
  (panel.filter (fun c => c.zero && decide (c.cutoff = n))).map fun c => (c.model, c.temp)

theorem changed :
    (zeroPairs 64).filter (fun k => !(zeroPairs 32).contains k) = [(0,2)] ∧
    (zeroPairs 32).filter (fun k => !(zeroPairs 64).contains k) = [(6,4)] := by decide

#print axioms checked
#print axioms coverage
#print axioms complete
#print axioms archive
#print axioms figure
#print axioms sensitivity
#print axioms by_cutoff
#print axioms changed
end Gap.Panel
""")
    return '\n'.join(output)

def sources(text):
    head, tail = text.split('-- AlV3, 2 K, N=32')
    tail = '-- AlV3, 2 K, N=32' + tail
    sets = ['PanelSet' + letter for letter in 'ABCDEFG']
    starts = [tail.index('-- ' + names[i] + ', 2 K, N=32') for i in (0,5,8,11,12,13,14)]
    starts.append(tail.index('def panel : List Case :='))
    for i,name in enumerate(sets):
        group = tail[starts[i]:starts[i+1]]
        audits = ''.join('#print axioms ' + n + '\n' for n in
                         re.findall(r'theorem (group\d+_checked)',group))
        yield dest.with_name(name+'.lean'), head + group + audits + 'end Gap.Panel\n'
    header = ''.join('import ' + name + '\n' for name in sets)
    header += '\nnamespace Gap.Panel\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n\n'
    yield dest, header + tail[starts[-1]:]

if __name__ == '__main__':
    for path,source in sources(render(export())):
        if sys.argv[1:] == ['--write']:
            path.write_bytes(source.encode())
        elif sys.argv[1:]:
            raise SystemExit('Use no arguments for verification or --write for generation')
        require(path.read_bytes().replace(b'\r\n', b'\n') == source.encode(), 'Lean export mismatch')
    print('Verified 210 records and exported row budgets in',dest.name)
