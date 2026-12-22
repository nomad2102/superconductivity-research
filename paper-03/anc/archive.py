"""Replay the paper's conditional pooling test, without any original run data.
Usage: python archive.py PATH_TO_ORIGINAL_ZENODO_ZIP
"""
import csv
import hashlib
import io
import math
import sys
from pathlib import Path
from zipfile import ZipFile
HASH = "b334ccbcb80ee405946d8275da335e19404fa38f4a9f9c4ae691738753881025"
STEP = 0.05

def load(ZIP):
    if hashlib.sha256(ZIP.read_bytes()).hexdigest() != HASH:
        raise ValueError("Unexpected Zenodo ZIP")
    with ZipFile(ZIP) as z:
        def read(name, time=False):
            rows = {}
            for r in csv.DictReader(io.StringIO(z.read("phils_plots/"+name+".csv").decode())):
                key = float(r['tp']), float(r['beta'])
                if not key[1].is_integer():
                    raise ValueError(key)
                if time:
                    key += (int(r['TAU']),)
                    if float(r['MEAN_I']) != 0:
                        raise ValueError(key)
                elif int(r['L']) != 8:
                    raise ValueError(key)
                if key in rows:
                    raise ValueError(key)
                rows[key] = r
            return rows

        for u in (-10, -5):
            eq, chi = (read(f"Ps_vs_beta/Ps_{name}_U{u}_L8_data") for name in ("eqt", "int"))
            time = read(f"Ps_vs_tau/Ps1_tau_U{u}", True)
            if set(eq) != set(chi) or set(time) != {
                    (h, b, j) for h, b in eq for j in range(int(20*b)+1)}:
                raise ValueError("Unmatched channels")
            for h, b in sorted(eq):
                yield (u, h, int(b), eq[h, b], chi[h, b],
                       [time[h, b, j] for j in range(int(20*b)+1)])


def simpson(y):
    if len(y) < 3 or not len(y) % 2:
        raise ValueError("Need an even number of steps")
    return STEP/3*(y[0]+y[-1]+4*math.fsum(y[1::2])+2*math.fsum(y[2:-1:2]))



def audit(path):
    counts=[0,0,0]
    omitted=[]
    rows=[]
    for u,h,b,eq,chi,ts in load(path):
        y=[float(t['MEAN_R']) for t in ts]
        if min(y) <= 0:
            raise ValueError("retained means not all positive")
        target=float(chi['Ps1'])
        pooled=simpson(y)
        tol=(1+b)*(5.e-9+1.e-13)
        gap=target-pooled
        counts[0 if gap>tol else 1 if gap<-tol else 2]+=1
        lower=max(gap-tol,0)/(target+5.e-9+1.e-13)
        rows.append((u,h,b,len(y),pooled,target,tol,lower))
        if lower>0:
            omitted.append(lower)
        if (u,h,b)==(-10,0.,10):
            print("Example midpoint",y[len(y)//2],"quadrature",pooled,
                  "response",target,"conditional omitted fraction >=",lower)
    if counts!=[85,26,1]:
        raise ValueError(counts)
    print('Higher, lower, within rounding:',*counts)
    print('Omitted fraction lower bounds exceeding 10%, 25%, 50%:',
          *(sum(v>t for v in omitted) for t in (.1,.25,.5)))
    return rows


if __name__=='__main__':
    audit(Path(sys.argv[1]))
