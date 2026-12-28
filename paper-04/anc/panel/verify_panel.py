"""Replay both sides of the finite classification without invoking a solver."""
import csv
import json
import numpy as np
from robust import ROOT, verify, require, read_checked
from existence import run


def table(name):
    with (ROOT/name).open() as f:
        rows=list(csv.DictReader(f))
    index = {(r['label'],int(r['T_K']),int(r['N'])):r for r in rows}
    require(len(index)==len(rows),'duplicate '+name)
    return index


def recheck():
    record = json.loads((ROOT/'run.json').read_text())
    read_checked('results.csv',record['hashes']['results.csv'])
    read_checked('forecasts.json',record['hashes']['forecasts.json'])
    results=table('results.csv')
    radii=table('robust.csv')
    bridge=table('bridge.csv')
    predictions = verify()
    for r in predictions:
        key = r['label'],r['T_K'],r['N']
        require(key in radii and radii[key]=={k:('' if v is None else str(v)) for k,v in r.items()},
                'radius table mismatch')
    require(len(predictions)==len(radii)==110 and set(radii)==set(bridge),'exclusion count')
    require(sum(bool(r['weighted_units']) for r in radii.values())==90,'weighted coverage')
    require(all(r['meets_hypotheses']=='True' for r in bridge.values()),'weaker balance only')
    print('Verified 110 signed and 90 weighted exclusions with coefficient radii.',flush=True)
    run()
    nonzero=table('existence.csv')
    require(len(results)==210 and len(nonzero)==100 and not set(radii)&set(nonzero)
            and set(radii)|set(nonzero)==set(results),'partition')
    for key,r in results.items():
        sign = key in radii
        require((r['state']=='zero' if sign else r['state']=='nonzero'),'state '+str(key))
        require(r['signed_basic']==r['signed_residual']==str(sign),'signed '+str(key))
        require(r['dynamic']==str(sign and bool(radii[key]['weighted_units'])),'weighted '+str(key))
        if not sign:
            require(int(nonzero[key]['coefficient_units'])>=1,'coefficient radius')
    print('All 210 finite outcomes agree with their independent witnesses.',flush=True)


if __name__=='__main__':
    recheck()
