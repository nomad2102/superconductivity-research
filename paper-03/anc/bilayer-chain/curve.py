"""Figure data at fixed chemical potential, with a second basis convention.
Only the beta=10 points carry the interval guarantees in certificates.csv.
"""
from pathlib import Path
import csv
import math
from test_chain import site_major

HERE=Path(__file__).resolve().parent

def curves():
    with (HERE/'certificates.csv').open() as f:
        settings=list(csv.DictReader(f))
    for rec in settings:
        a,g,nu=int(rec['sites']),-int(rec['U']),float(rec['nu'])
        if a!=4:
            continue
        for h in range(5,126,5):
            r=site_major(a,g,nu,h=h)
            if h==100:
                for key in ['pair','acceptance']:
                    if abs(r[key]-float(rec[key+'_lo']))>1.e-9:
                        raise ValueError(key)
                if abs(r['upper']/float(rec['half_moment_hi'])-1)>1.e-8:
                    raise ValueError('sign or basis error')
            drawlog=max(0.,math.log10(r['pair']/(8*r['upper']**2)))
            yield dict(A=a,g=g,nu=nu,beta=h/10,pair=r['pair'],upper=r['upper'],
                       log10_count=drawlog,acceptance=r['acceptance'])

if __name__=='__main__':
    rows=list(curves())
    with (HERE/'curve.csv').open('w',newline='') as f:
        out=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
    for i in [0,3,7,15,19,24,25,28,32,40,44,49]:
        row=rows[i]
        print('g, beta, P, log10 count, acceptance:',
              *(round(row[k],6) for k in ['g','beta','pair','log10_count','acceptance']))
