"""Post hoc full-resolution replication, including cases outside the retest set."""
import sys
import csv
from decisions import ROOT, models, scan, check, record

def main(write):
    rows=[]
    for m in models():
        rows.extend(scan(m,t,128,2048) for t in [*range(10,151,5),300])
        print(m[0],sum(x['gain_D'] for x in rows if x['panel']==m[0]),flush=True)
    bykey={(r['panel'],r['T_K']):r for r in rows}
    check(len(bykey)==270,'panel size')
    with (ROOT/'refined.csv').open() as f:
        for rr in csv.DictReader(f):
            row=bykey[rr['panel'],int(rr['T_K'])]
            check(all(abs(float(rr[k])-v)<1.e-10 for k,v in row.items() if k!='panel'),'retest')
    record('full.csv',rows,write)
    print({k:sum(r[k]<1 for r in rows) for k in ['feasible','U','S','D']})
    print({k:sum(r[k] for r in rows) for k in ['gain_D','gain_S','strict_D','strict_S']})

if __name__=='__main__':
    main('--write' in sys.argv)
