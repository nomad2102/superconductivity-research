"""Reconstruct the three-band calibration input for validation/compare.py."""
from dataclasses import dataclass
import hashlib
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


@dataclass
class Spectrum:
    name: str
    energy: np.ndarray
    coupling: np.ndarray     # weights per energy, including quadrature
    dos: np.ndarray          # integer relative weights
    evidence: dict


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
