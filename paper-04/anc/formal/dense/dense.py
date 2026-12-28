"""Run an exact Lean replay of the stored matrix products on the CPU.

The theorem audit checks the exported rows independently. This driver reads
the corresponding inputs by key and supplies the remaining dense witnesses.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import numpy as np

ROOT = Path(__file__).resolve().parent
def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def write_row(dst, numbers):
    print(' '.join(map(str, numbers)), file=dst)

def export(folder, panel, target):
    inputs = (panel/'forecasts.json').read_bytes()
    require(hashlib.sha256(inputs).hexdigest() == (panel/'seal.sha256').read_text().split()[0],
            'forecast seal')
    require(hashlib.sha256((panel/'coefficients.npz').read_bytes()).hexdigest()
            == json.loads(inputs)['coefficients'], 'coefficient file')
    records = {}
    for p in folder.glob('PanelSet*.lean'):
        txt = p.read_text('utf8')
        for idx, entry in re.findall(r'def c(\d+) : Case := ⟨(.*?)⟩', txt, re.S):
            require(int(idx) not in records, 'duplicate record')
            records[int(idx)] = entry
    names = re.search(r'def names : List String := (\[.*?\])',
                      (folder/'PanelNumbers.lean').read_text('utf8'),re.S)
    names = json.loads(names[1])
    require(sorted(records)==list(range(210)), 'panel indices')
    with np.load(panel/'coefficients.npz') as arrays, np.load(panel/'congruences.npz') as congr, \
         np.load(panel/'existence.npz') as inv, target.open('w', encoding='ascii', newline='\n') as dst:
        require((len(arrays.files),len(congr.files),len(inv.files))==(210,110,200),'file counts')
        seen = set()
        for k in range(210):
            entry = records[k]
            data = [list(map(lambda t:int(t,0), re.findall(r'0x[\da-fA-F]+|\d+', s)))
                    for s in re.findall(r'\[([^\]]*)\]',entry)]
            numbers = list(map(int,re.findall(r'\d+',re.sub(r'\[[^\]]*\]','',entry))))
            model, temp, cutoff = numbers[:3]
            key = f'{names[model]}_{temp}_{cutoff}'
            require(key not in seen and key in arrays.files,key)
            seen.add(key)
            b = 1 if model < 11 else 3
            m = b*cutoff
            packed = arrays[key]
            require(packed.shape==(2*cutoff+1,b,b) and packed.dtype.kind=='i',key)
            blocks = [sum(int(v) << (48*i) for i,v in enumerate(packed[:,a,j]))
                      for a in range(b) for j in range(b)]
            require(int(packed.min())>=0 and int(packed.max())<2**48 and data[0]==blocks,key)
            if '.zero' in entry:
                require(len(data)==3 and len(numbers)==5,key)
                write_row(dst,[model,temp,cutoff,0,*numbers[3:],0])
                mat = congr[key]
            else:
                require('.root' in entry and len(data)==2 and len(numbers)==6,key)
                write_row(dst,[model,temp,cutoff,1,*numbers[3:]])
                X = [(-1 if r & 1 else 1)*((r >> 1) & (2**63-1)) for r in data[1]]
                require(X==inv[key+'_x'].tolist(),key)
                mat = inv[key+'_y']
                data.append([])
            require(mat.shape==(m,m) and mat.dtype.kind=='i',key)
            for row in data:
                write_row(dst,row)
            for row in mat.tolist():
                write_row(dst,row)
    print('Matched keys, centers and packed coefficients of 210 systems.',flush=True)

def run(args):
    panel = args.panel.resolve()
    lean = str(args.lean.resolve()) if args.lean else shutil.which('lean')
    if not lean:
        raise RuntimeError('supply --lean')
    version = subprocess.check_output([lean,'--version'],cwd=ROOT,text=True)
    require('version 4.12.0,' in version, version)
    cc = str(Path(lean).with_name('leanc.exe' if os.name=='nt' else 'leanc'))
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='panel-products-') as folder:
        build = Path(folder)
        target = build/'proof-data.txt'
        export(ROOT.parent,panel,target)
        env['LEAN_PATH'] = str(build)
        for mod, parent in [('PanelNumbers', ROOT.parent),('PanelProducts', ROOT)]:
            cmd = [lean,'-j','1','-o',str(build/(mod+'.olean'))]
            if not args.interpret:
                cmd.extend(['-c',str(build/(mod+'.c'))])
            subprocess.run([*cmd,mod+'.lean'],env=env,check=True,cwd=parent)
        if args.interpret:
            cmd = [lean,'-j','1','--run','PanelProducts.lean',str(target)]
        else:
            exe = build/('recompute.exe' if os.name=='nt' else 'recompute')
            subprocess.run([cc,'-O1','-o',str(exe),str(build/'PanelNumbers.c'),
                            str(build/'PanelProducts.c')],cwd=ROOT,env=env,check=True)
            cmd = [str(exe),str(target)]
        subprocess.run(cmd,check=True,cwd=ROOT,env=env)

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--panel',type=Path,default=(ROOT.parent/'panel' if (ROOT.parent/'panel').is_dir() else ROOT.parent.parent/'panel'))
    parser.add_argument('--lean',type=Path)
    parser.add_argument('--interpret',action='store_true')
    run(parser.parse_args())