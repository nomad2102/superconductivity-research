"""Offline validation from the extracted ancillary directory."""
from pathlib import Path
from hashlib import sha256
import subprocess, sys, os, re, csv, json, runpy
root=Path(__file__).resolve().parent
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
os.environ['PYTHONUTF8']='1'
def run(folder,name,*arguments):
    print(name,*arguments,flush=True)
    subprocess.run([sys.executable,'-B',name,*arguments],cwd=root/folder,check=True)

if __name__=='__main__':
    with (root/'SHA256.csv').open() as f:
        for row in csv.DictReader(f):
            if sha256((root/row['path']).read_bytes()).hexdigest()!=row['sha256']:
                raise ValueError('Changed file '+row['path'])
    formal = root/'formal'
    verifier = runpy.run_path(str(formal/'verify.py'))
    order,imports = verifier['graph']()
    report = json.loads((formal/'audit.json').read_text('utf8'))
    files = {k:dict(sha256=verifier['digest'](formal/(k+'.lean')), imports=imports[k]) for k in order}
    requested = set(re.findall(r"^#print axioms (\S+)",(formal/'PaperFour.lean').read_text('utf8'),re.M))
    if files != report['sources'] or requested != set(report['declarations']):
        raise ValueError('Proof inventory or source mismatch')
    if any(set(xs)-verifier['ALLOWED'] for xs in report['declarations'].values()):
        raise ValueError('Unexpected proof dependencies')
    print('Matched manifest and archived proof audit.', len(files), 'modules,',
          len(requested),'declarations. Use formal/verify.py for the Lean rebuild.',flush=True)
    for script in ('interval.py','independent.py','branch.py','cutoffs.py'):
        run('.',script)
    if '--math-only' not in sys.argv:
        run('panel','numerical.py')
        run('panel','existence.py','--extra')
        run('panel','verify_panel.py')
        run('formal','panel4generate.py')
    print('Replay complete.',flush=True)
