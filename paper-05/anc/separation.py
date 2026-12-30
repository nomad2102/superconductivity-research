"""Recheck the Al20 separation on the full frequency space using rational arithmetic."""
import csv, sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'independent'))
from models import panels,require,KB

def check():
    with (ROOT/'independent/certificates.csv').open() as f:
        rows=list(csv.DictReader(f))
    require(len(rows)==len(set((r['panel'],r['T_K']) for r in rows))==270,'record set')
    require(Counter(r['improved'] for r in rows)==
            dict(baseline=164,envelope=30,witness=73,alternative=1,sharper=2),'record counts')
    require(all(r['improved']=='baseline' for r in rows if r['T_K']=='300'),'room-temperature decisions')
    cases={(r['panel'],int(r['T_K'])):r for r in rows if r['original']=='open'}
    require(set(cases)=={('Al20',45),('C12.5',40),('CaC6',35)},'selection')
    for case,upper,limit in [(('C12.5',40),'0.999029','0.00009367'),(('CaC6',35),'0.981200','0.00024183')]:
        require(F(cases[case]['sharper_hi'])<=F(upper) and F(cases[case]['mixed2_hi'])<=F(limit),'displayed ceiling')
    r=cases['Al20',45]
    panel,=panels({'Al20'})
    a=panel.pairs[0,1]
    b=panel.low_energy()[0,1]
    capacities=panel.capacity((0,1))
    require(panel.dos==[123,186] and sum(a)==sum(b)==F(47547,2000),'mass')
    require(all(0<=x<=c and 0<=y<=c for x,y,c in zip(a,b,capacities,strict=True)),'capacity')
    i=panel.energy.index(F('58.75'))
    require(capacities[:i]==b[:i] and sum(b[i+1:])==0 and F('.15069')<b[i]<F('.15070')
            and F('.59321')<capacities[i]<F('.59322'),'witness form')
    n=128
    # A deliberately loose, independent diagonal tail estimate, using pi > 3.
    C=panel.r0*(max(panel.energy)/(6*KB*45))**2
    d=2*C/(n*(2*n+1))
    W,L,Y=map(F,(r['W_hi'],r['mixed2_hi'],r['alternative_lo']))
    q=F('0.994361')
    require(min(q-d,q-W)>0 and (q-d)*(q-W)>L,'full-frequency upper bound')
    require(Y>F('1.011617') and F('0.989')*Y>1 and F('1.005')*q<1,'scale range')
    print('Al20 at 45 K. Upper limits on head, mixed square, tail',float(W),float(L),float(d))
    print('Strict separation for common scales 0.989 to 1.005, checked by exact determinants')
    print('R0, C, d',float(panel.r0),float(C),float(d))
    return W,L,d,Y

if __name__=='__main__':
    check()
