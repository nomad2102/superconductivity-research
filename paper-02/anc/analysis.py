"""Compare two sampling rules on one set of converged bands. Hartree throughout."""
from dataclasses import dataclass
import csv, json, math, sys
from pathlib import Path

HOME = Path(__file__).resolve().parent
DATA = json.loads((HOME/'bands.json').read_bytes())
U = .004
E_TO_CM = math.sqrt(4.3597447222071e-18/(10.811*1.66053906660e-27))/(2*math.pi*29979245800*.529177210903e-10)
RTPI=math.sqrt(math.pi)


def require(x,*v):
    if not x:
        raise ValueError(v)


@dataclass
class Spectrum:
    n: int
    mu: float
    s: float
    energy: float
    lines: list

    def select(self,m):
        require(self.n%m==0,'unnested')
        step=self.n//m
        # Each full star belongs entirely inside or entirely outside
        # this sublattice, since its point operations are unimodular.
        points=[(k,num,levels) for k,num,levels in self.lines if all(a%step==0 for a in k)]
        require(sum(num for _,num,_ in points)==m**3,'star count',self.n,m)
        return [(num*2/m**3,x) for k,num,levels in points for x in levels]


def f(z):
    return math.erfc(z)/2-z*math.exp(-z*z)/(2*RTPI)


def g(z):
    return (.5*z*z-.25)*math.exp(-z*z)/RTPI


def spectra(n,w):
    return [Spectrum(**{k:v for k,v in row.items() if k in Spectrum.__annotations__})
            for row in DATA[f'{n}-{w}']]


def charge(grid,mu,s):
    return math.fsum(w*f((x-mu)/s) for w,x in grid)


def B(grid,mu,s):
    return 16*mu + math.fsum(w*((x-mu)*f((x-mu)/s)+s*g((x-mu)/s)) for w,x in grid)


def slope(z):
    return (1.5-z*z)*math.exp(-z*z)/RTPI


def check_branch(grid,s,l,r,depth=0):
    """Numerical range check for the root bracket. No directed rounding."""
    require(depth<25,'ambiguous root interval',l,r)
    qlo=qhi=deriv=0.
    for w,x in grid:
        a,b=(x-r)/s,(x-l)/s
        vals=[f(a),f(b)]
        vals.extend(f(p) for p in (-math.sqrt(1.5),math.sqrt(1.5)) if a<p<b)
        qlo+=w*min(vals)
        qhi+=w*max(vals)
        ds=min(slope(a),slope(b))
        if a < -math.sqrt(2.5) < b or a < math.sqrt(2.5) < b:
            ds=min(ds,slope(math.sqrt(2.5)))
        deriv+=w*ds
    if qlo>16+1e-9 or qhi<16-1e-9 or deriv>1e-9:
        return depth
    mid=(l+r)/2
    return max(check_branch(grid,s,l,mid,depth+1),check_branch(grid,s,mid,r,depth+1))


def fix(grid,mu,s):
    # Local charge root. No assumption of a unique global MP chemical potential.
    l,r=mu-2*s,mu+2*s
    require(charge(grid,l,s)<16<charge(grid,r,s),'unbracketed root')
    check_branch(grid,s,l,r)
    for _ in range(53):
        mid=(l+r)/2
        if charge(grid,mid,s)<16:
            l=mid
        else:
            r=mid
    t=(l+r)/2
    require(abs(charge(grid,t,s)-16)<1.e-10)
    return t


def curvature(E):
    return ((E[0]-E[1])+(E[2]-E[1]))/(2*U*U)


def shift(a,m,new_width=None):
    coarse,full=a.select(m),a.select(a.n)
    mu,s=a.mu,new_width/200 if new_width is not None else a.s
    root=fix(coarse,mu,s)
    base=B(full,mu,a.s)
    return B(coarse,mu,s)-base,B(coarse,root,s)-base,root-mu,charge(coarse,mu,s)-16


def wav(k):
    return math.copysign(math.sqrt(abs(k))*E_TO_CM,k)


def compare(n,m,w,target=None):
    if target is None:
        target=w
    high=spectra(n,w)
    low=spectra(m,target)
    held,fixN,drift,dN=zip(*(shift(a,m,target) for a in high))
    kh=curvature([a.energy for a in high])
    kl=curvature([a.energy for a in low])
    ka,kb=kh+curvature(held),kh+curvature(fixN)
    return dict(dense=n,coarse=m,width_Ry=w/100,dense_cm=wav(kh),coarse_cm=wav(kl),
         fixed_mu_cm=wav(ka),fixed_charge_cm=wav(kb),residual_cm=wav(kb)-wav(kl),target_Ry=target/100,
         dK_observed=kl-kh,dK_fixed_mu=ka-kh,dK_fixed_charge=kb-kh,
         max_charge_error=max(map(abs,dN)),max_mu_step_meV=max(map(abs,drift))*27211.386245988)



def mode(n,w):
    raw=DATA[f'{n}-{w}']
    a=spectra(n,w)
    top=0.
    for row,state in zip(raw,a):
        require(row["iterations"]>0 and row["scf_error_Ha"]>=0)
        full=state.select(n)
        require(abs(state.s-w/200.) < 1e-12 and state.n==n)
        require(abs(charge(full,state.mu,state.s)-16)<1e-8)
        M=math.fsum(wt*state.s*g((x-state.mu)/state.s) for wt,x in full)
        require(abs(M-row['M'])<1e-12)
        top=max(top,max(abs(f((lev[-1]-state.mu)/state.s)) for _,_,lev in state.lines))
    for row,sign in zip(raw,(-1,0,1)):
        for i,(geo,center) in enumerate(zip(row['geometry'],raw[1]['geometry'])):
            for j,(a1,b1) in enumerate(zip(geo,center)):
                require(abs((a1-b1)-sign*(0,1,-1)[i]*(j==1)*U)<2.e-8,'geometry',n,w,a1,b1,i,j)
    e=curvature([p.energy for p in a])
    proj=[(r['forces'][4]-r['forces'][7])/2 for r in raw]
    kf=(proj[0]-proj[2])/(2*U)
    sm=curvature([p['M'] for p in raw])
    return dict(n=n,width_Ry=w/100,force_cm=wav(kf),energy_cm=wav(e),
                corrected_cm=wav(2*e-kf),internal_cm=wav(e-sm),K_MP_Ha=sm,
                highest_abs_occ=top,stress_zz_kbar=raw[1]['stress'][8]*KBAR,
                stress_xx_kbar=raw[1]['stress'][0]*KBAR)


KBAR=4.3597447222071e-18/(.529177210903e-10)**3/1e8


def enhanced(n,m,w,target,kind):
    r=compare(n,m,w,target)
    source=spectra(n,w)
    goal=spectra(m,target)
    k=curvature([a.energy for a in source])
    km=curvature([row['M'] for row in DATA[f'{n}-{w}']])
    r['slope_cm']=wav(k+km*(target/w-1)) if n==m else ''
    r['kind']=kind
    r['change_pct']=100*(r['coarse_cm']/r['dense_cm']-1)
    r['error_pct']=100*abs(r['residual_cm']/r['coarse_cm'])
    r['direction_ok']=(r['fixed_charge_cm']-r['dense_cm'])*(r['coarse_cm']-r['dense_cm'])>0
    r['relative_ok']=r['error_pct']<=1
    r['absolute_ok']=abs(r['residual_cm'])<=1
    r['residual_micro_eV']= (r['dK_fixed_charge']-r['dK_observed'])*U**2*27.211386245988e6
    r['dF_meV_atom']=(goal[1].energy-source[1].energy)*27211.386245988/3.
    a=DATA[f'{n}-{w}'][1]['stress']
    b=DATA[f'{m}-{target}'][1]['stress']
    r['max_stress_kbar']=max(abs(x-y)*KBAR for x,y in zip(a,b))
    occ=[]
    for state in source:
        grid=state.select(m)
        sw=target/200
        mu=fix(grid,state.mu,sw)
        occ.extend(abs(f((x-mu)/sw)) for wt,x in grid[11::12])
    r['target_top_abs_occ']=max(occ)
    return r


def make_tables():
    mods=[mode(*map(int,key.split('-'))) for key in DATA]
    cases=[(n,4,w,w,'thinning') for w in (4,3,2) for n in (8,12)]
    cases.extend([(16,m,2,2,'thinning') for m in (4,8)])
    cases.extend((n,n,w,t,'retrospective') for n in (4,8,12)
                 for w,t in [(4,3),(3,2),(2,3),(3,4)])
    if '16-3' in DATA:
        cases.append((16,16,2,3,'forecast'))
    cases.extend((n,n,2,1,'forecast') for n in (4,8,12) if f'{n}-1' in DATA)
    results=[enhanced(*case) for case in cases]
    return mods,results


def write_or_check(name,rows):
    path=HOME/name
    if '--record' in sys.argv:
        with path.open('w',newline='') as f:
            writer=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
            writer.writeheader()
            writer.writerows(rows)
        return
    ref=list(csv.DictReader(path.read_text().splitlines()))
    require(len(ref)==len(rows),name)
    for a,b in zip(ref,rows):
        require(a.keys()==b.keys())
        for key,x in b.items():
            if isinstance(x,float):
                if key.endswith('_Ry'):
                    rt,at=1.e-5,1.e-16
                elif 'occ' in key:
                    rt,at=2.e-6,1.e-290
                elif key.endswith('_Ha') or key.startswith('dK') or key=='max_charge_error':
                    rt,at=1.e-6,1.e-10
                elif key.endswith('_pct') or key.endswith('_kbar'):
                    rt,at=1.e-6,1.e-6
                else:
                    rt,at=2.e-8,2.e-5
                require(math.isclose(float(a[key]),x,rel_tol=rt,abs_tol=at),
                        name,key,a[key],x)
            else:
                require(a[key]==str(x),name,key,a[key],x)



def check_chronology():
    from datetime import datetime
    from hashlib import sha256
    checks=list(csv.DictReader((HOME/'chronology.csv').read_text().splitlines()))
    datasets=[DATA]
    if (HOME/'precision.json').is_file():
        datasets.append(json.loads((HOME/'precision.json').read_bytes()))
    require(len(checks)==12+(len(datasets)-1)*6)
    xml={r['xml_sha256'] for ds in datasets for a in ds.values() for r in a}
    seen=set()
    for run in checks:
        tag=run['case']
        require(run['xml_sha256'] in xml and run['xml_sha256'] not in seen,tag)
        seen.add(run['xml_sha256'])
        inp=HOME/'inputs'/(tag+'.in')
        require(sha256(inp.read_bytes()).hexdigest()==run['input_sha256'],tag)
        start=datetime.fromisoformat(run['start_local'])
        require(start < datetime.fromisoformat(run['end_local']),tag)
        if not tag.startswith('crystal-precision16'):
            f=HOME/(tag.split('-mgb2-')[0]+'-forecast.json')
            require(sha256(f.read_bytes()).hexdigest()==run['forecast_sha256'],tag)
            require(json.loads(f.read_bytes())['frozen_local']==run['frozen_local'],tag)
            require(datetime.fromisoformat(run['frozen_local'])<start,tag)
    print('Input deck digests, XML identifiers and local chronology verified.')


def forecasts(results):
    import hashlib
    tags={'width16':'f7feba663c0374e515aeeb7bcd486036254b6bb4e5060af16674d0b03aac9ba6',
          'narrow':'cfd999e67ac88e58500fb93857c05d7210a8bf45af68600184fa1a66ab2a2451'}
    saved={}
    for key,digest in tags.items():
        data=(HOME/('crystal-'+key+'-forecast.json')).read_bytes()
        require(hashlib.sha256(data).hexdigest()==digest,'forecast file',key)
        f=json.loads(data)['forecast']
        if key=='width16':
            saved[16]=f
        else:
            for row in f['predictions']:
                saved[row['mesh']]=row
            contrast=f['contrast_12_minus_8']
    trials={r['dense']:r for r in results if r['kind']=='forecast'}
    require(trials.keys()==saved.keys()=={4,8,12,16})
    cases=[('grid '+str(n),trials[n],saved[n]) for n in [16,4,8,12]]
    keys=['dense_cm','coarse_cm','fixed_charge_cm','fixed_mu_cm']
    cases.append(('12 minus 8',{k:trials[12][k]-trials[8][k] for k in keys},contrast))
    out=[]
    for case,r,forecast in cases:
        for label,key in [('fixed_charge','fixed_charge_cm'),('held_mu','fixed_mu_cm'),
                          ('unchanged','dense_cm')]:
            prediction,actual,source=r[key],r['coarse_cm'],r['dense_cm']
            saved_value=forecast[label]['target_cm'] if label!='unchanged' else forecast['source_cm']
            require(abs(prediction-saved_value)<1.e-5,'forecast mismatch',case,label)
            rel=100*abs(prediction-actual)/abs(actual)
            out.append(dict(case=case,model=label,source_cm=source,prediction_cm=prediction,
                            actual_cm=actual,residual_cm=prediction-actual,error_pct=rel,
                            direction=(prediction-source)*(actual-source)>0,
                            relative_pass=rel<=1,absolute_pass=abs(prediction-actual)<=1))
    return out


def contrasts(modes):
    table={(r['n'],round(100*r['width_Ry'])):r for r in modes}
    for (n,s),first in table.items():
        for m,t in ((n+4,s),(n,s-1)):
            if (m,t) not in table:
                continue
            last=table[m,t]
            x,y=(DATA[f'{i}-{j}'][1] for i,j in [(n,s),(m,t)])
            dr=[(b-a)*KBAR for a,b in zip(x['stress'],y['stress'])]
            yield dict(n_from=n,n_to=m,width_from=s/100,width_to=t/100,
                       dForce=last['force_cm']-first['force_cm'],
                       force_pct=100*(last['force_cm']/first['force_cm']-1),
                       dEnergy=last['energy_cm']-first['energy_cm'],
                       energy_pct=100*(last['energy_cm']/first['energy_cm']-1),
                       dF_meV_atom=(y['energy']-x['energy'])*27211.386245988/3,
                       max_stress_kbar=max(map(abs,dr)),dzz_kbar=dr[8])


def precision(kind):
    rows=DATA['16-2'],DATA['16-3']
    def area(t):
        energies=[x['energy'] for x in t]
        return (energies[0]-energies[1])+(energies[2]-energies[1]) # Ry, half difference
    A,B=map(area,rows)
    margin=B-.99**2*A
    limit=abs(margin)/(2*(1+.99**2))
    bases=[mode(16,s) for s in (2,3)]
    prediction=compare(16,16,2,3)
    tol=rows[0][0]['conv_thr_Ry']
    result=dict(setting=kind,threshold_Ry=tol,source_cm=bases[0]['energy_cm'],
                target_cm=bases[1]['energy_cm'],margin_Ry=margin,break_even_Ry=limit)
    for key in ['force_cm','energy_cm','corrected_cm']:
        result[key[:-3]+'_pct']=100*(bases[1][key]/bases[0][key]-1)
    fixed=prediction['fixed_charge_cm']
    result.update(fixed_charge_cm=fixed,held_mu_cm=prediction['fixed_mu_cm'],
                  prediction_pct=100*(fixed/bases[0]['energy_cm']-1))
    correction=[]
    for state in spectra(16,2):
        grid=state.select(16)
        t=.03/2
        dN=charge(grid,state.mu,t)-16
        chi=math.fsum(wt*slope((x-state.mu)/t)/t for wt,x in grid)
        require(chi>0)
        correction.append(.5*dN*dN/chi)
    held=prediction['fixed_mu_cm']
    result['quadratic_cm']=wav((held/E_TO_CM)**2+curvature(correction))-held
    def percent(lower,upper):
        return 100*(math.sqrt(lower/upper)-1)
    for code,eps in [('nominal',(2*tol,2*tol)),
                     ('xml',tuple(sum(t[i]['scf_error_Ha']*(1,2,1)[i] for i in range(3)) for t in rows))]:
        result[code+'_min_pct']=percent(B-eps[1],A+eps[0])
        result[code+'_max_pct']=percent(B+eps[1],A-eps[0])
    return result


def check_precision():
    baseline=precision('original')
    path=HOME/'precision.json'
    if not path.exists():
        return [baseline]
    saved=DATA.copy()
    try:
        DATA.update(json.loads(path.read_bytes()))
        tight=precision('tighter')
        require(abs(tight['threshold_Ry']-1e-11)<1e-16)
    finally:
        DATA.clear()
        DATA.update(saved)
    return [baseline,tight]

if __name__=='__main__':
    check_chronology()
    modes,results=make_tables()
    write_or_check('modes.csv',modes)
    write_or_check('comparisons.csv',results)
    write_or_check('contrasts.csv',list(contrasts(modes)))
    write_or_check('forecasts.csv',forecasts(results))
    write_or_check('precision.csv',check_precision())
    from statistics import median
    retrospective=[r for r in results if r['kind']=='retrospective']
    print('Median absolute errors (source, linear, held, fixed):',
          *(round(median(abs(r[k]-r['coarse_cm']) for r in retrospective),6)
            for k in ['dense_cm','slope_cm','fixed_mu_cm','fixed_charge_cm']))
    print(('Recorded' if '--record' in sys.argv else 'Verified'),len(modes),'triples,',
          len(results),'predictions.')
    print('Upper-band |occupation|, input and fixed-charge target maxima:',
          max(m['highest_abs_occ'] for m in modes),max(r['target_top_abs_occ'] for r in results))
    for row in results:
        if row['kind']=='forecast':
            print('grid',row['dense'],'fixed-charge prediction, recomputation, difference:',
                  *(round(row[k],6) for k in ('fixed_charge_cm','coarse_cm','residual_cm')))
