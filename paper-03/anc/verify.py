"""Run the independent tests and regenerate numerical output in a temporary copy.
No external downloads. Optional argument: local path to the digest-checked data ZIP.
"""
import csv, math, os, subprocess, sys
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent

def compare(a,b):
    with a.open() as src, b.open() as copy:
        old, new=list(csv.DictReader(src)),list(csv.DictReader(copy))
    if not old or len(old)!=len(new):
        raise ValueError(a)
    exact=a.name=='certificates.csv'
    for x,y in zip(old,new):
        if x.keys()!=y.keys():
            raise ValueError('columns',a)
        for k,v in x.items():
            if y[k]!=v and (exact or not math.isclose(float(v),float(y[k]),rel_tol=1e-8,abs_tol=1e-35)):
                raise ValueError(a,k,v,y[k])
    print(a.parent.name,a.name,len(old),'records matched.',flush=True)


def main():
    env={**os.environ, 'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','MKL_NUM_THREADS':'1'}
    if not __debug__:
        raise ValueError('Run with assertions enabled')
    with TemporaryDirectory() as wd:
        base=Path(wd)/'anc'
        copytree(HERE,base)
        def run(*args):
            print('Running',*args[:2],flush=True)
            subprocess.run([sys.executable,'-B',*args],cwd=base,env=env,check=True)
        run('tilt.py')
        if len(sys.argv)==2:
            run('archive.py',str(Path(sys.argv[1]).resolve()))
        for folder,cert,sampler in [('bilayer-hopping','hopping.py','sample_dimer.py'),
                                    ('bilayer-chain','certify.py','sample.py')]:
            run('-m','unittest','discover','-s',folder,'-v')
            for name,table in [(cert,'certificates.csv'),(sampler,'samples.csv')]:
                target=Path(folder)/table
                run(str(Path(folder)/name))
                compare(HERE/target,base/target)
        run('-m','unittest','discover','-s','bilayer-contact','-v')
        run('bilayer-contact/contact.py')
        compare(HERE/'bilayer-contact/certificates.csv',base/'bilayer-contact/certificates.csv')
        run('bilayer-chain/curve.py')
        compare(HERE/'bilayer-chain/curve.csv',base/'bilayer-chain/curve.csv')
    print('All requested checks passed.')

if __name__=='__main__':
    main()
