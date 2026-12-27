"""Scale of dependence from the translation-averaged moving block bootstrap.
Coordinates and observable estimating equations only. No pre levels or labels.
"""
import os
for t in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[t]='1'
from pathlib import Path
import numpy as np
import pandas as pd
from concurrent.futures import ProcessPoolExecutor
from model import generate, select, N, CANDIDATES, basis
from estimation import change, diff
OUT=Path(__file__).resolve().parents[1]/'output'
SCALES=np.array([1,2,3,4,6,8,12,16,24])
CAND=np.array(CANDIDATES)
KEYS=['first','form','wald','spline']

def build_links(side):
    b=SCALES.astype(float)
    sm=np.minimum(b,side)
    big=np.maximum(b,side)
    h=sm-(sm**2-1)/(3*big)
    return h*h-1-b*b/(N*N)*(side*side-1)

BASE=1-SCALES**2/(N*N)
BASE=BASE/BASE[0]
LINK=np.stack([build_links(l) for l in CAND])
LINK-=LINK[:,[0]]*BASE[None,:]
dd=np.minimum(np.arange(N),N-np.arange(N))
windows=np.maximum(0,1-dd[None,:]/SCALES[:,None])
kernels=np.einsum('bi,bj->bij',windows,windows).reshape(len(SCALES),-1)
def fit(v):
    # v: channels by sides. Compare all candidate lengths under a nonnegative slope.
    res=v/v[:,[0]]-BASE
    slope=np.maximum(0.,(res@LINK.T)/(LINK**2).sum(axis=1))
    errors=np.sum((res[:,None,:]-slope[:,:,None]*LINK[None,:,:])**2,axis=2)
    loc=np.argmin(errors,axis=1)
    best=slope[np.arange(len(loc)),loc]
    return np.where(best>0,CAND[loc],0),best,errors

def scores(o):
    g,r,d,s=o['g'],change(o),o['d'],o['s']
    e=g.mean()
    b=basis(s)
    v=g/g.sum()-(1-g)/(1-g).sum()
    tau=v@r/(v@d)
    beta=np.linalg.solve(b.T@((d*v)[:,None]*b),b.T@(r*v))
    q=np.column_stack([d,r,r-tau*d,b*(r-d*(b@beta))[:,None]])
    mu1=g@q/g.sum()
    mu0=(1-g)@q/(1-g).sum()
    h=(g-e)[:,None]*(q-mu0-g[:,None]*(mu1-mu0))
    field=np.zeros((h.shape[1],N,N))
    field[:,o['x'],o['col']]=h.T
    return field

def profile(field):
    trans=np.fft.fft2(field)
    power=trans.real**2+trans.imag**2
    merged=np.concatenate([power[:3],power[3:].sum(axis=0,keepdims=True)])
    cov=np.fft.ifft2(merged).real/(N*N)
    return cov.reshape(4,-1)@kernels.T

def task(arg):
    rep,side,group=arg
    ob,h=generate(rep if group=='main' else rep+side*100000,side)
    o=select(ob,h['selected'])
    z=profile(scores(o))
    L,p,_=fit(z)
    rows=[]
    for j,key in enumerate(KEYS):
        row=dict(rep=rep,design=group,side=side,score=key,estimate=int(L[j]),
                 exact=int(L[j]==side),near=int(abs(L[j]-side)<=2),
                 slope=p[j],no_fit=int(p[j]==0))
        row.update({'v'+str(b):z[j,i] for i,b in enumerate(SCALES)})
        rows.append(row)
    return rows

def analyze(out=OUT,workers=5):
    import json
    cfg=json.loads((out/'configuration.json').read_text())
    tasks=[(rep,8,'main') for rep in range(1,cfg['replications']+1)]
    tasks.extend((rep,side,'stress') for side in [4,6,8,12,16]
                 for rep in range(1,cfg['recovery_per_side']+1))
    with ProcessPoolExecutor(max_workers=workers) as p:
        z=pd.DataFrame([row for rows in p.map(task,tasks,chunksize=8) for row in rows])
    z.to_csv(out/'scores.csv',index=False)
    col=['v'+str(b) for b in SCALES]
    rows=[]
    for (design,side,key),g in z.groupby(['design','side','score']):
        v=g[col].to_numpy()
        chosen,slope,err=fit(v.mean(axis=0,keepdims=True))
        row=dict(design=design,side=side,score=key,exact=g.exact.mean(),
                 mcse=g.exact.sem(),near=g.near.mean(),median=g.estimate.replace(0,np.nan).median(),
                 mae=np.abs(g.estimate.replace(0,np.nan)-side).mean(),mean_fit=chosen[0],null=g.no_fit.mean(),
                 fitted_slope=slope[0])
        row.update(dict(zip(col,v.mean(0)/v[:,0].mean())))
        rows.append(row)
    summary=pd.DataFrame(rows)
    summary.to_csv(out/'summary_scores.csv',index=False)
    print(summary[['design','side','score','exact','near','median','mae','mean_fit','null','v24']].round(4).to_string(index=False))
if __name__=='__main__': analyze()
