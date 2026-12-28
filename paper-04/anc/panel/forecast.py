"""Coefficient-only forecasts. No nonlinear solve or read of solved data."""
import datetime
import hashlib
import json
import sys

import numpy as np

from sources import HERE, METHOD, SCALE, TEMPERATURES, inputs, digest
sys.path.insert(0,str(METHOD))
from gain import gain
from signed import matrices
from signed_residual import certify,enclosure


def ratios(K):
    v = np.ones(len(K))
    for _ in range(100):
        y = K@v
        assert y.min()>0 and np.isfinite(y).all()
        r = y/v
        v = y/y.max()
    return float(r.min()),float(r.max())


def evaluate(li,ci,dos):
    L,C = li/SCALE,ci/SCALE
    n = len(L)//2
    w = np.tile(dos,n).astype(float)
    M = 2*L[0]+C
    v = M.sum(axis=1)
    static = np.sum(1/(2*np.arange(n)+1))*np.max((M@v)/v)
    A,B,d = matrices(L,C)
    K = abs(A)
    D = d+B.sum(axis=1)
    lo,hi = ratios(K/d)
    dynamic,witness,history = gain(L,C,steps=8,details=True)
    g = enclosure(A,B,d)
    t = 1/np.hypot(1.,g)
    low = t/D
    high = 1/(d+B@t)
    T = abs((A*((low+high)/2))@A)+(K*((high-low)/2))@K
    one = ratios(high[:,None]*K)
    two = ratios(high[:,None]*T)
    sym = (w[:,None]*A+A.T*w)/2
    score = float(np.linalg.eigvalsh(sym/np.sqrt(np.outer(w*D,w*D)))[-1])
    slack = float(((w*(D+d)-w@B)/(w*d)).min())
    abscissa = float(np.linalg.eigvals(A/D[:,None]).real.max())
    signed = certify(L,C,dos)
    if signed["excluded"]:
        assert signed["slack"]>1.000001 and signed["margin"]>1e-6
    return dict(static=float(static),absolute_lower=lo,absolute_upper=hi,
                unweighted=history[0],dynamic=dynamic,history=history,
                one_lower=one[0],one_upper=one[1],two_lower=two[0],two_upper=two[1],
                linear_abscissa=abscissa,basic_score=score,basic_slack=slack,
                basic=bool(score<1 and slack>0),signed=signed,
                witness=np.rint(witness.ravel()/witness.max()*10**15).astype(np.int64).tolist())


def index():
    return {p.name:digest(p) for p in
            [*(HERE/name for name in ("protocol.md","fig1-note.md","fig1.csv","inputs.json","sources.py","forecast.py")),
             *(METHOD/name for name in ("gain.py","signed.py","signed_residual.py"))]}


def pack_key(label,T,n):
    return f"{label}_{T}_{n}"


def run():
    cases = inputs()
    assert json.loads((HERE/"inputs.json").read_text())=={s.name:s.evidence for s in cases}
    rows,coeff = [],{}
    for s in cases:
        for n in (32,64):
            for T in TEMPERATURES:
                li,ci = s.kernel(T,n)
                key = pack_key(s.name,T,n)
                coeff[key] = np.concatenate([li,ci[None]])
                result = evaluate(li,ci,s.dos)
                rows.append(dict(label=s.name,T=T,N=n,**result))
        print("Completed forecasts for",s.name,flush=True)
    np.savez_compressed(HERE/"coefficients.npz",**coeff)
    info = dict(created=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                hashes=index(),coefficients=digest(HERE/"coefficients.npz"),forecasts=rows)
    encoded = (json.dumps(info,indent=2,allow_nan=False)+"\n").encode()
    (HERE/"forecasts.json").write_bytes(encoded)
    (HERE/"seal.sha256").write_text(hashlib.sha256(encoded).hexdigest()+"  forecasts.json\n")


def load():
    assert digest(HERE/"forecasts.json")==(HERE/"seal.sha256").read_text().split()[0]
    data = json.loads((HERE/"forecasts.json").read_text())
    assert data["hashes"]==index() and data["coefficients"]==digest(HERE/"coefficients.npz")
    return data["forecasts"]


if __name__=="__main__":
    if (HERE/"seal.sha256").exists():
        print(len(load()),"sealed predictions present. Run in a fresh copy to recreate.")
    else:
        run()
