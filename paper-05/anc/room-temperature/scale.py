"""How large a common change of every coupling could reach the model threshold at 300 K?"""
from pathlib import Path
import csv,sys
from fractions import Fraction as F
from collections import Counter
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'independent'))
from optimal import optimality, extreme
from head import eigen,assemble
from models import require,panels
from bounds import transfer,mixed_square,original_tail,top2,moments,envelopes
from certify import N,M

def solve(panel):
    r0,c,table=transfer(panel,300,N)
    rows=[moments(table,v) for v in panel.rows]
    old,d=original_tail(c[1],N)
    mix=min(old,mixed_square(c[1],r0,N))
    def form(items):
        return assemble(rows,items,panel.dos)
    def physical(assignment):
        return form({pair:moments(table,mass) for pair,mass in assignment.items()})
    def ceiling(head):
        return top2(head,mix,d,True)
    origin=eigen(*physical(panel.pairs))
    _,step=envelopes(panel,300,N,M)
    envelope=eigen(*form(step[0]))
    lower=origin[0]
    upper=ceiling(envelope[1])
    require(upper<1 and 0<lower<=upper,'original comparison')
    result=dict(panel=panel.name,assignment='reported',finite_optimum='unproven',
                origin_lo=origin[0],origin_hi=ceiling(origin[1]),envelope_hi=upper,
                min_diff_lo='',complement_hi='',extreme_lo='',extreme_hi='')
    if len(panel.dos)==2:
        first,last=[physical({(0,1):extreme(panel,F(1),rev)}) for rev in (False,True)]
        feasible=eigen(*first)
        require(feasible[0]<=upper,'step versus feasible')
        if feasible[0]>lower:
            result['assignment']='low'
            lower=feasible[0]
        result.update(extreme_lo=feasible[0],extreme_hi=feasible[1])
        try:
            detail=optimality(first,last,F(1),deflation_divisor=8)
        except ValueError as error:
            if str(error) not in ('Trial difference approaches zero','Complement not below trial',
                           'Eigenvector box not verified','Unexpected comparison width'):
                raise
            result['finite_optimum']=str(error)
        else:
            require(detail['low_hi']>=origin[0],'optimality check')
            upper=min(upper,ceiling(detail['low_hi']))
            result.update(finite_optimum='unique low fill',min_diff_lo=detail['min_diff_lo'],
                          complement_hi=detail['complement_hi'])
    require(0<lower<=upper<1,'ordered comparison')
    result.update(score_lo=lower,score_hi=upper,factor_lo=1/upper,factor_hi=1/lower,
                  possible_gain_pct_hi=100*(upper/origin[0]-1))
    return result

def directed(name,x):
    if type(x) is str:
        return x
    n=10**10
    i=(x*n).__floor__() if name.endswith('_lo') else (x*n).__ceil__()
    sign='-' if i<0 else ''
    return sign+str(abs(i)//n)+'.'+str(abs(i)%n).zfill(10)

def run(write=False):
    path=ROOT/'scale.csv'
    results=[]
    for panel in panels():
        row=solve(panel)
        record={k:directed(k,v) for k,v in row.items()}
        print(panel.name,record['finite_optimum'],record['factor_lo'],record['factor_hi'],flush=True)
        results.append(record)
    require(len(results)==9,'nine reconstructed panels')
    if write:
        with path.open('w',newline='') as fp:
            w=csv.DictWriter(fp,fieldnames=results[0].keys(),lineterminator='\n')
            w.writeheader()
            w.writerows(results)
    else:
        with path.open() as fp:
            saved=list(csv.DictReader(fp))
        for r0,r in zip(saved,results,strict=True):
            for k,v in r.items():
                if v==r0[k]:
                    continue
                require((k.endswith('_lo') and F(v)>=F(r0[k])) or (k.endswith('_hi') and F(v)<=F(r0[k])),
                        (r0['panel'],k,v,r0[k]))
    print(Counter(r['finite_optimum'] for r in results))

if __name__=='__main__':
    run(sys.argv[1:]==['--write'])
