"""Check the revision's claims and source tree without loading the eigensolver."""
import csv, json, re
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from separation import check,require,ROOT

def run():
    check()
    for report,src,count in [('audit-revision.json','Revision.lean',6),('audit.json','PaperFive.lean',68)]:
        folder=ROOT/'formal'
        s=(folder/src).read_text(encoding='utf8')
        record=json.loads((folder/report).read_text())
        require(sha256(s.encode()).hexdigest()==record['source_sha256_lf'],'proof source')
        declarations=record['declarations']
        require(len(declarations)==count and all(set(d)<={'propext','Quot.sound','Classical.choice'}
                for d in declarations.values()),'dependencies')
        require(set(re.findall(r'^#print axioms (\S+)',s,re.M))==set(declarations),'audit')
    with (ROOT/'independent/optimal.csv').open() as fp:
        rows=list(csv.DictReader(fp))
    index={(r['panel'],int(r['T_K']),int(r['pct'])):r for r in rows}
    require(len(rows)==len(index)==99,'optimal records')
    exact=[r for r in rows if r['panel']!='CaC6']
    require(len(exact)==93,'two-band tests')
    require(all(F(r['min_diff_lo'])>0 and F(r['complement_hi'])<F(r['low_lo']) for r in exact),'test diagnostics')
    for pct,n in [(0,32),(5,23),(10,15)]:
        subset=[r for (p,t,d),r in index.items() if d==pct and (p,t)!=('Al20',45)]
        require(len(subset)==32 and sum(F(r['upper_hi'])<1 for r in subset)==n and
                sum(F(r['low_lo'])>1 for r in subset)==32-n,'Table 8')
    for key,field,maximum in [(('C12.5',40,0),'upper_hi','.986878'),(('C10',60,10),'upper_hi','.992840'),
                (('C10',60,10),'low_hi','.992779'),(('Al20',45,0),'high_hi','.976210'),
                (('Al20',45,0),'low_hi','1.0116175965'),(('Al20',45,0),'upper_hi','1.0117007305')]:
        require(F(index[key][field])<=F(maximum),str(key))
    require(F(index['Al20',45,0]['low_lo'])>=F('1.0116175962'),'Al20 optimum')
    with (ROOT/'room-temperature/scale.csv').open() as fp:
        scales={r['panel']:r for r in csv.DictReader(fp)}
    require(len(scales)==9 and sum(r['finite_optimum']=='unique low fill' for r in scales.values())==8,
            '300 K choices')
    require(all(F(r['possible_gain_pct_hi'])<F('.667') for r in scales.values()),'300 K gains')
    best=scales['C05']
    require(F(best['score_lo'])>=F('.1320476111') and F(best['score_hi'])<=F('.1320516282') and
            F(best['origin_lo'])>=F('.1311775552') and F(best['factor_lo'])>F('7.57279')
            and F(best['factor_hi'])<F('7.57303'),'300 K margins')
    tex=(ROOT.parent/'main.tex').read_text(encoding='utf8')
    inputs=re.findall(r'^\\tableinput ([-a-z]+\.tex)$',tex,re.M)
    require(len(set(inputs))==6 and all((ROOT.parent/f).is_file() for f in inputs),'table bodies')
    require(tex.count(r'\begin{table}')==8 and tex.count(r'\tableinput ')==6 and
            all(t in tex for t in ['1.0117007305','0.986878','0.992840','0.994361','196','74','7.57303','0.667','1.00115',
                'Ivan Chukhryaev','Independent Researcher','0000-0002-9645-591X']),'manuscript text')
    print('Checked both proof records, table inputs and new thresholds.')

if __name__=='__main__':
    run()
