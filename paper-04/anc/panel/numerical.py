"""Recompute the panel method counts and equation residuals from packed arrays."""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import json, csv
from robust import ROOT, read_checked, require
from forecast import evaluate, pack_key
from solve import verify_direct


def audit():
    doc=json.loads(read_checked('forecasts.json',(ROOT/'seal.sha256').read_text().split()[0]))
    read_checked('coefficients.npz',doc['coefficients'])
    record=json.loads((ROOT/'run.json').read_text())
    for name,h in record['hashes'].items():
        read_checked(name,h)
    with (ROOT/'results.csv').open() as f:
        rows=list(csv.DictReader(f))
    count={}
    maximum=0
    with np.load(ROOT/'coefficients.npz',allow_pickle=False) as kernels, \
         np.load(ROOT/'solutions.npz',allow_pickle=False) as sol:
        require(len(rows)==len(kernels.files)==210,'coverage')
        for row in rows:
            key=pack_key(row['label'],int(row['T_K']),int(row['N']))
            p=kernels[key]
            dos=np.array([412,104,249] if p.shape[1]==3 else [1])
            a=evaluate(p[:-1],p[-1],dos)
            for name,res in [('dynamic',a['dynamic']<1),('two_step',a['two_upper']<1),
                             ('signed_basic',a['basic']),('signed_residual',a['signed']['excluded'])]:
                require(row[name]==str(res),key+' changed numerical decision '+name)
                count[name]=count.get(name,0)+int(res)
            for seed in ['1','10']:
                x,z=sol[key+'_'+seed]
                residual,other=verify_direct(p,int(row['T_K']),x)
                maximum=max(maximum,residual)
                require(residual<1.1e-10 and np.max(abs(z-other))<1e-10,'residual '+key)
                require((max(abs(x))<1e-5)==(row['state']=='zero'),'state '+key)
    require(list(count.values())==[90,110,110,110],'method totals')
    print('Recomputed numerical decisions',count,'maximum residual in meV',maximum)


if __name__=='__main__':
    audit()
