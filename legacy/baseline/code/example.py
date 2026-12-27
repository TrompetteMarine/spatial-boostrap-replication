"""Estimate the held-out panel from its two observed CSVs. No latent audit file is read."""
from pathlib import Path
import numpy as np
import pandas as pd
from model import discover, labels
from estimation import estimate, balance
ROOT=Path(__file__).resolve().parents[1]
def observed(data=ROOT/'data'):
    a,b=[pd.read_csv(data/f'panel_{group}.csv.gz') for group in ('A','B')]
    assert (a.arm=='A').all() and (b.arm=='B').all()
    assert a.id.nunique()==1788 and b.id.nunique()==3462
    z=pd.concat([a,b]).sort_values(['id','time'])
    assert (z.groupby('id').size()==12).all()
    assert z.groupby('id').arm.nunique().max()==1
    assert (z.time.to_numpy().reshape(-1,12)==np.arange(-6,6)).all()
    assert z[z.time<0].D.max()==0 and z[z.time>=0].groupby('id').D.nunique().max()==1
    h=z[z.time==0]
    return dict(x=h.row.to_numpy(),col=h.col.to_numpy(),g=(h.arm=='A').to_numpy(float),
                s=h.s.to_numpy(),d=h.D.to_numpy(float),y=z.Y.to_numpy().reshape(-1,12))

def run_example():
    o=observed()
    pre=o['y'][:,:6].mean(1)
    l,dx,dy,_=discover(o['x'],o['col'],pre)
    guess=labels(o['x'],o['col'],l,dx,dy)
    w=balance(o,guess,True)
    base,cal=estimate(o),estimate(o,w)
    print(f"A = {int(o['g'].sum())}    B = {int((1-o['g']).sum())}")
    print(f"Fitted side {l}   offsets ({dx}, {dy})")
    print(f"First stage {base['fs']:.6f}    reduced form {base['rf']:.6f}")
    print(f"Observed Wald {base['mean']:.6f}    adjusted Wald {cal['mean']:.6f}")
    print('Observed spline at s = .20, .50, .80',base['theta'][[20,50,80]])
    print('Adjustment assumes equal source counts and a uniform baseline distribution.')
    return o,base,cal,guess
if __name__=='__main__': run_example()
