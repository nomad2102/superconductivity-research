"""Solve independently reconstructed dense equations after sealing predictions."""
import csv
import datetime
import json

import numpy as np

from sources import HERE, KB, SCALE, digest, inputs
from forecast import load, pack_key


def rebuild(s,T,n,packed):
    # Recompute each lag directly in energy units. The sealed integer
    # coefficients define the exact comparison if a last digit rounds differently.
    h = np.pi*KB*T
    e2 = s.energy*s.energy
    alt = np.array([(s.coupling*(e2/(e2+(2*h*r)**2))[:,None,None]).sum(axis=0)
                    for r in range(2*n)])
    alt_c = .26*np.broadcast_to(s.dos/s.dos.sum(),packed[-1].shape)
    err = max(abs(alt-packed[:-1]/SCALE).max(),abs(alt_c-packed[-1]/SCALE).max())
    assert err <= 5.1e-13
    # Build in sheet-major order, independently of the test implementation.
    m = len(s.dos)
    i = np.tile(np.arange(n),m)
    a = np.repeat(np.arange(m),n)
    b = a[:,None]
    left = packed[abs(i[:,None]-i),b,a]
    right = packed[i[:,None]+i+1,b,a]
    A = (left+right-packed[-1,b,a])/SCALE
    B = (left-right)/SCALE
    return h,h*(2*i+1),A,B,float(err)


def iterate(h,w,A,B,seed):
    x = np.full_like(w,seed)
    z = np.ones_like(w)
    for count in range(1,30001):
        r = np.hypot(w,x)
        z = 1+(h/w)*(B@(w/r))
        y = h*(A@(x/r))/z
        residual = float(abs(y-x).max())
        if not np.isfinite(residual) or residual<1e-10 or count==30000:
            break
        x = .5*(x+y)
    return x,z,count,residual


def verify_direct(packed,T,x):
    """Explicit sums over source sheets and frequencies without a dense operator."""
    n = (len(packed)-1)//2
    h = np.pi*KB*T
    w = h*(2*np.arange(n)+1)
    gap = x.reshape(-1,n)
    denom = np.sqrt(gap*gap+w*w)
    out = np.zeros_like(gap)
    z = np.ones_like(gap)
    j = np.arange(n)
    for i in range(n):
        # Sum over j and source sheet b for each destination a.
        near = packed[abs(i-j)]/SCALE
        far = packed[i+j+1]/SCALE
        z[:,i] += np.einsum("jab,bj->a",near-far,w/denom)/(2*i+1)
        out[:,i] = h*np.einsum("jab,bj->a",near+far-packed[-1]/SCALE,gap/denom)/z[:,i]
    return float(abs(out-gap).max()),z.ravel()


def run():
    rows = load()
    models = {s.name:s for s in inputs()}
    data = np.load(HERE/"coefficients.npz")
    results = []
    solutions = {}
    for row in rows:
        label,T,n = row["label"],row["T"],row["N"]
        key = pack_key(label,T,n)
        packed = data[key]
        h,w,A,B,err = rebuild(models[label],T,n,packed)
        r = dict(label=label,T_K=T,N=n,bands=len(models[label].dos),kernel_error=err)
        xs = []
        state = []
        for seed in (1,10):
            x,z,count,residual = iterate(h,w,A,B,seed)
            direct,z2 = verify_direct(packed,T,x)
            maxgap = float(abs(x).max())
            status = ("unresolved" if not(residual<1e-10 and direct<1.1e-10
                      and abs(z-z2).max()<1e-10 and z.min()>=1-1e-12)
                      else ("zero" if maxgap<1e-5 else "nonzero"))
            state.append(status)
            xs.append(x)
            r.update({f"steps_{seed}":count,f"resid_{seed}_meV":residual,
                      f"direct_{seed}_meV":direct,f"max_{seed}_meV":maxgap,
                      f"status_{seed}":status})
            solutions[key+"_"+str(seed)] = np.stack((x,z))
        r["seed_difference_meV"] = float(abs(xs[0]-xs[1]).max())
        r["state"] = state[0] if state[0]==state[1] else "mixed"
        for name,k in (("static","static"),("absolute","absolute_upper"),
                       ("unweighted","unweighted"),("dynamic","dynamic"),
                       ("one_step","one_upper"),("two_step","two_upper")):
            r[name] = row[k]<1
        r["signed_basic"] = row["basic"]
        r["signed_residual"] = row["signed"]["excluded"]
        r["signed_reason"] = row["signed"].get("reason","")
        r["either"] = r["dynamic"] or r["signed_residual"]
        r["any_simple"] = any(r[k] for k in ("static","absolute","unweighted",
                                               "one_step","two_step","signed_basic"))
        results.append(r)
        if T==128 and n==64:
            print("Both seeds and direct checks",label,flush=True)
    with (HERE/"results.csv").open("w",newline="") as fp:
        writer = csv.DictWriter(fp,fieldnames=results[0],lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    np.savez_compressed(HERE/"solutions.npz",**solutions)
    record = dict(completed=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  hashes={k:digest(HERE/k) for k in ("forecasts.json","solve.py","results.csv","solutions.npz")})
    (HERE/"run.json").write_text(json.dumps(record,indent=2)+"\n")


if __name__=="__main__":
    run()
