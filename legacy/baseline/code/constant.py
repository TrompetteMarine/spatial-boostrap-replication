"""Falsification experiment with a constant post-window causal effect.
Use common random numbers for the original and the constant-effect designs."""
import os
for t in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[t]='1'
from pathlib import Path
import numpy as np
import pandas as pd
from concurrent.futures import ProcessPoolExecutor
from model import BASE, N, F, target, generate, select, labels, discover
from estimation import estimate,suff,pairs,collapse
OUT=Path(__file__).resolve().parents[1]/'output'
OBS=target()
def one_constant(rep):
    obs,h=generate(rep)
    mask=h['selected']
    o=select(obs,mask)
    pre=o['y'][:,:6].mean(1)
    l,dx,dy,_=discover(o['x'],o['col'],pre)
    guess=labels(o['x'],o['col'],l,dx,dy)
    constant={**o,'y':h['y0'][mask].copy()}
    constant['y'][:,6:]+=OBS['mean']*o['d'][:,None]*F
    rows=[]
    for design,data in [('constant',constant),('varying',o)]:
        u=estimate(data)
        truth=np.full(101,OBS['mean']) if design=='constant' else OBS['theta']
        stats=suff(data)
        for key,j in [('site',0),('learned',7)]:
            v=stats if key=='site' else collapse(stats,guess,(N//l)**2)
            z=pairs(v,999,np.random.default_rng([BASE,rep,11,j]))
            contrast=z[:,1]-z[:,3]
            full=np.column_stack([z[:,:4],contrast])
            assert np.isfinite(full).all()
            lo,hi=np.quantile(full,[.025,.975],axis=0)
            tr=np.r_[OBS['mean'],truth[[20,50,80]],truth[20]-truth[80]]
            cv=((lo<=tr)&(tr<=hi)).astype(float)
            rows.append(dict(rep=rep,design=design,blocks=key,mean=u['mean'],
                    contrast=u['theta'][20]-u['theta'][80],true_contrast=tr[4],
                    reject_zero=float(lo[4]>0 or hi[4]<0),mean_cover=cv[0],
                    pointwise=cv[1:4].mean(),contrast_cover=cv[4],
                    contrast_width=hi[4]-lo[4],spline_mse=np.mean((u['theta']-truth)**2),
                    pooled_mse=np.mean((u['mean']-truth)**2)))
    return rows
def analyze(out=OUT,reps=1200,workers=5):
    with ProcessPoolExecutor(max_workers=workers) as p:
        x=pd.DataFrame([row for rows in p.map(one_constant,range(1,reps+1),chunksize=2) for row in rows])
    x.to_csv(out/'constant.csv',index=False)
    z=x.groupby(['design','blocks']).mean().drop(columns='rep')
    z['spline_rmse']=np.sqrt(z.pop('spline_mse'))
    z['pooled_rmse']=np.sqrt(z.pop('pooled_mse'))
    z['reject_mcse']=x.groupby(['design','blocks']).reject_zero.sem()
    z.to_csv(out/'summary_constant.csv')
    print(z.round(5).to_string())
if __name__=='__main__': analyze()
