"""Re-elaborate each source in order into a fresh output directory. Python 3.11+."""
from __future__ import annotations
import hashlib, os, sys, shutil, subprocess, tempfile, re
from pathlib import Path

HOME=Path(__file__).resolve().parent
ORDER=('Def Integer Error Secant Row Tail Dominated Far Cover Head Data Lower '
       'Upper Limit Embed Mixture Optimal Physical Theorem Corollary').split()
TARGETS=('paper_one','dominated_area','partial_exclusion','transfer_exists','exclude_above','optimal','gamma_optimal',
         'head_rem','glue','area_uniform','gamma_uniform','mixture','form_limit','mixed','moment_cap')
def require(x,msg):
    if not x: raise SystemExit(msg)
def main():
    os.chdir(HOME)
    env={**os.environ,'LEAN_NUM_THREADS':'1'}
    local=HOME/'lean-4.12.0-windows/bin'
    if local.is_dir():
        env['PATH']=str(local)+os.pathsep+env['PATH']
    lean=shutil.which('lean',path=env['PATH'])
    lake=shutil.which('lake',path=env['PATH'])
    require(lean and lake,'Use Lean/Lake v4.12.0 and Mathlib v4.12.0.')
    version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
    require('4.12.0' in version,version)
    paths=subprocess.check_output([lake,'env',sys.executable,'-c',
        'import os;print(os.environ["LEAN_PATH"])'],env=env,text=True).strip()
    out=Path(tempfile.mkdtemp(dir=HOME/'.lake',prefix='audit-'))
    env['LEAN_PATH']=os.pathsep.join([str(out),paths])
    report=[version,'Trust boundary: native_decide for the four closed arithmetic checks.']
    print('Fresh output',out,flush=True)
    for stem in ORDER:
        name='Area'+stem
        path=HOME/(name+'.lean')
        src=path.read_text(encoding='utf-8-sig')
        require(not re.search(r'(?m)^\s*(?:axiom|opaque|unsafe|sorry|admit)\b',src),name)
        require('native_decide' not in src or stem in ('Lower','Data'),name)
        for dep in re.findall(r'(?m)^import (Area\w+)',src):
            require((out/(dep+'.olean')).is_file(),'Out of order dependency '+dep)
        p=subprocess.run([lean,'-j','1','-o',str(out/(name+'.olean')),path.name],env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf8',errors='replace')
        (out/(name+'.log')).write_text(p.stdout,encoding='utf8')
        require(not p.returncode and not re.search(r'sorryAx|error:|warning:',p.stdout),p.stdout)
        report.append(name+'.lean '+hashlib.sha256(path.read_bytes()).hexdigest())
        report.extend(p.stdout.strip().splitlines())
        print(name,'OK',flush=True)
    text='\n'.join(report)+'\n'
    for name in TARGETS:
        require(f"'Area.{name}' depends on axioms:" in text,'missing '+name)
    for names in re.findall(r'depends on axioms: \[([^]]*)\]',text):
        require(set(names.split(', ')) <= {'propext','Classical.choice','Quot.sound','Lean.ofReduceBool'},names)
    (HOME/'area-axioms.txt').write_text(text,encoding='utf8',newline='\n')
    print('All',len(ORDER),'modules passed. Axioms in area-axioms.txt.')
if __name__=='__main__': main()
