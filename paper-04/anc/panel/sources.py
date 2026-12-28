"""Input-only construction for the preregistered finite coefficient models."""
import csv
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[1]/"materials"
METHOD = HERE.parent/"mgb2-bound-novelty"
SCALE = 10**12
KB = 1.380649e-23/1.602176634e-22  # meV/K
TEMPERATURES = (2,4,8,16,32,64,128)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


@dataclass
class Spectrum:
    name: str
    energy: np.ndarray
    coupling: np.ndarray     # weights per energy, including quadrature
    dos: np.ndarray          # integer relative weights
    evidence: dict

    def kernel(self,T,n):
        e = self.energy
        freq = 2*np.pi*KB*T*np.arange(2*n)
        response = 1/(1+(freq[:,None]/e)**2)
        L = np.einsum("if,fab->iab",response,self.coupling)
        C = np.tile(.26*self.dos/self.dos.sum(),(len(self.dos),1))
        assert np.isfinite(L).all() and np.isfinite(C).all()
        lag = np.rint(SCALE*L).astype(np.int64)
        c = np.rint(SCALE*C).astype(np.int64)
        assert lag.min()>=0 and c.min()>0 and np.all(np.diff(lag,axis=0)<=0)
        return lag,c


def scalar_inputs():
    with (ARCHIVE/"epw_runs.csv").open() as fp:
        lookup = {r["sha256"]:r for r in csv.DictReader(fp)}
    selected = [p for p in sorted((ARCHIVE/"epw").glob("*.a2f")) if p.stem!="B2Mg"]
    assert len(selected)==11
    for path in selected:
        record = lookup[digest(path)]
        assert record["formula"]==path.stem and float(record["muc"])==.13
        data = np.array([list(map(float,x.split())) for x in path.read_text().splitlines()
                         if len(x.split())==21 and x.strip()[0].isdigit()])
        assert data.shape==(500,21) and np.isfinite(data).all()
        energy, a2f = data[:,0],data[:,1]
        assert energy.min()>0 and (np.diff(energy)>0).all() and a2f.min()>=0
        step = (energy[-1]-energy[0])/(len(energy)-1)
        weights = 2*a2f*step/energy
        expected = data[-1,11]
        assert expected>0 and abs(weights.sum()/expected-1)<=1e-5
        evidence = dict(record,lambda_recomputed=float(weights.sum()),
                        lambda_printed=float(expected),spacing_meV=float(step))
        yield Spectrum(path.stem,energy,weights[:,None,None],np.array([1]),evidence)


def band_inputs():
    # Sanna et al., Table I upper panel, rows for the initial Fermi sheet.
    target = np.array([[301,136,257],[546,239,479],[427,198,367]])/1000
    dos = np.array([412,104,249])
    weighted = dos[:,None]*target
    defect = lambda M: float(np.linalg.norm(M-M.T)/np.linalg.norm(M))
    assert defect(weighted)<.03 and defect(dos[:,None]*target.T)>.1
    meta = dict(dos_per_eV_spin=(dos/1000).tolist(),lambda_table=target.tolist(),
                reciprocity_defect=defect(weighted),transpose_defect=defect(dos[:,None]*target.T))
    coords = np.loadtxt(HERE/"fig1.csv",skiprows=1,delimiter=",")
    panel = [(0,1),(2,),(3,),(4,5),(6,),(7,),(8,),(9,),(10,)]
    x = coords[coords[:,0]==2,2]
    energy = 200*(x-96.5359)/(276.485-96.5359)
    assert len(energy)==200 and energy.min()>0 and (np.diff(energy)>0).all()
    density = np.zeros((len(x),3,3))
    for k,pathids in enumerate(panel):
        i,j = divmod(k,3)
        a = coords[np.isin(coords[:,0],pathids)]
        assert np.all(a[:,1]==j+1) and (np.diff(a[:,2])>0).all()
        zero = [100.808,143.057,185.288][i]
        mark = [72.660,114.891,157.122][i]
        density[:,i,j] = np.clip((zero-np.interp(x,a[:,2],a[:,3]))*.4/(zero-mark),0,.6)
    weights = density*(2*np.gradient(energy)/energy)[:,None,None]
    raw = weights.sum(axis=0)
    assert raw.min()>0
    yield Spectrum("CaC6-figure",energy,weights*(target/raw),dos,
                   dict(meta,lambda_raw=raw.tolist(),shape_factors=(target/raw).tolist(),
                        fig1_sha256=digest(HERE/"fig1.csv")))
    for e in (10,50,170):
        yield Spectrum(f"CaC6-E{e}",np.array([float(e)]),target[None,:,:],dos,dict(meta,energy_meV=e))


def inputs():
    assert json.loads((HERE/"locked.json").read_text())["sha256"]==digest(HERE/"protocol.md")
    return [*scalar_inputs(),*band_inputs()]


if __name__=="__main__":
    evidence = {s.name:s.evidence for s in inputs()}
    print(json.dumps(evidence["CaC6-figure"],indent=2))
    (HERE/"inputs.json").write_text(json.dumps(evidence,indent=2)+"\n")
