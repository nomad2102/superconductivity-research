"""Evaluate the sealed forecasts and compare simpler sufficient inequalities."""
import csv
import json
import numpy as np
from holdout import LABELS
from mesh import WORK, HERE, PRED, read, lag_for, require, digest
from analyze import OUT, ZERO
from signed_residual import certify, matrices, enclosure


def simpler(lag,c):
    """Retrospective comparison to absolute operators given the same enclosure."""
    A,B,d = matrices(lag,c)
    g = enclosure(A,B,d)
    t = 1/np.hypot(1.,g)
    lo = t/(d+B.sum(axis=1))
    hi = 1/(d+B@t)
    k = abs(A)
    T = abs((A*((lo+hi)/2))@A) + (k*((hi-lo)/2))@k
    def compare(M):
        x = np.ones(len(d))
        for _ in range(100):
            y = hi*(M@x)
            require(y.min()>0 and np.isfinite(y).all(),'ratio')
            r = y/x
            x = y/y.max()
        return float(r.min()),float(r.max())
    return (*compare(k),*compare(T))


def table(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def score(label):
    d = read(label)
    signed = json.loads((PRED/(label+'-signed.json')).read_text())
    require(signed['dynamic_sha256']==digest(PRED/(label+'-dynamic.json')),'dynamic hash')
    for f,h in signed['hashes'].items():
        require(digest(HERE.parent/'mgb2-bound-novelty'/f)==h,'changed coefficient test '+f)
    for f in (WORK/label/'MgB2.ephmat').iterdir():
        require(digest(f)==digest(WORK/(label+'retry')/'MgB2.ephmat'/f.name),'mismatched stream')
    b = [row for row in table(OUT/'blocks.csv') if row['label']==label+'retry']
    alt = table(OUT/(label+'-independent.csv'))
    require(len(b)==len(alt)==len(signed['blocks'])==len(d.blocks),'block count')
    out = []
    for i,(a,r,entry,s) in enumerate(zip(b,alt,signed['blocks'],d.blocks)):
        require(int(a['block'])==int(r['block'])==entry['block']==i,'order')
        require(int(a['rows'])==int(r['rows'])==entry['rows'],'row count')
        test = entry['test']
        static = float(a['static'])<1
        dynamic = float(a['dynamic'])<1
        either = static or float(a['envelope'])<1 or dynamic or test['excluded']
        require(a['zero']==r['zero'],'different zero classification')
        simpler_tests = (None,)*4
        if test['excluded']:
            require(test['slack']>1.000001 and test['margin']>1e-6 and
                    test['min_pivot']>1e-6 and test['cholesky_error']<1e-8,'signed guard')
            if not dynamic:
                simpler_tests = simpler(*lag_for(d,s))
        out.append(dict(label=label,block=i,rows=a['rows'],near_rows=a['near_rows'],
            static=static,dynamic=dynamic,signed=test['excluded'],combined=either,
            numerical_zero=a['zero']=='True',native_max_meV=a['max_abs_meV'],second_max_meV=r['max_meV'],
            absolute_lo=simpler_tests[0],absolute_hi=simpler_tests[1],
            twice_lo=simpler_tests[2],twice_hi=simpler_tests[3]))
    return out


def retrospective():
    chosen = []
    for label,j in [('k16q4',4),('k18q6',1)]:
        d = read(label)
        s = d.blocks[j]
        lag,c = lag_for(d,s)
        test = certify(lag,c,d.mult[d.ik[s]]*np.exp(-(d.energy[s]/.1)**2))
        chosen.append(dict(label=label,block=j,signed=test,simpler=simpler(lag,c)))
    (OUT/'retrospective.json').write_text(json.dumps(chosen,indent=2))


if __name__=='__main__':
    records = sum([score(label) for label in LABELS],[])
    with (OUT/'holdout.csv').open('w',newline='') as f:
        w = csv.DictWriter(f,fieldnames=records[0])
        w.writeheader()
        w.writerows(records)
    for method in ['static','dynamic','signed','combined','numerical_zero']:
        matched = [a for a in records if a[method]]
        print(method,len(matched),sum(int(a['rows']) for a in matched),
              sum(int(a['near_rows']) for a in matched),sum(not a['numerical_zero'] for a in matched))
    for a in records:
        if a['signed'] and not a['dynamic']:
            print(a['label'],a['block'],a['absolute_hi'],a['twice_hi'])
    retrospective()
