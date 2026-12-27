"""Displace a fraction of all sensor coordinates. The underlying data are unchanged."""
import os
for t in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[t]='1'
from pathlib import Path
import numpy as np
import pandas as pd
from concurrent.futures import ProcessPoolExecutor
from model import BASE, N, select, generate, labels, discover, target
from estimation import balance, ratio, change
from scale import scores,profile,fit
OUT=Path(__file__).resolve().parents[1]/'output'
TAU=target()['mean']
FRACS=[0,.10,.25,.50,.75,1.]
def relocation(rep):
    obs,h=generate(rep+4000000)
    mask=h['selected']
    o=select(obs,mask)
    pre=o['y'][:,:6].mean(1)
    stats=np.column_stack([np.ones(len(pre)),o['d'],change(o)])
    small=np.column_stack([o['g'][:,None]*stats,(1-o['g'][:,None])*stats])
    n=N*N
    rows=[]
    for j,fraction in enumerate(FRACS):
        rng=np.random.default_rng([BASE,rep,41,j])
        pos=np.arange(n)
        ix=rng.choice(n,size=int(n*fraction),replace=False)
        pos[ix]=rng.permutation(ix)
        x,y=np.divmod(pos[mask],N)
        o['x']=x
        o['col']=y
        d=discover(x,y,pre)
        l,dx,dy=d[:3]
        known=(8,*h['offset'])
        guess=labels(x,y,l,dx,dy)
        w=balance(o,guess,True)
        m=(N//l)**2
        sums=np.column_stack([np.bincount(guess,weights=u,minlength=m) for u in small.T])
        draws=rng.multinomial(m,np.repeat(1./m,m),size=999).astype(float)@sums
        v=draws[:,1:3]/draws[:,[0]]-draws[:,4:]/draws[:,[3]]
        lo,hi=np.quantile(v[:,1]/v[:,0],[.025,.975])
        ell=fit(profile(scores(o)))[0][3]
        rows.append(dict(rep=rep,frac=fraction,template=int(d[:3]==known),
            scorehit=int(ell==8),exact_mae=abs(ell-8) if ell>0 else np.nan,
            width=hi-lo,cover=int(lo<=TAU<=hi),adjusted=ratio(o,w),
            pooled=ratio(o),changed=np.mean(labels(x,y,*known)!=h['c'][mask])))
    return rows

def analyze(out=OUT,reps=500,workers=5):
    with ProcessPoolExecutor(max_workers=workers) as p:
        x=pd.DataFrame([row for rows in p.map(relocation,range(1,reps+1),chunksize=3) for row in rows])
    assert x.groupby('rep').pooled.std().max()<1.e-12
    x.to_csv(out/'relocation.csv',index=False)
    z=x.groupby('frac').agg(changed=('changed','mean'),template=('template','mean'),
            scorehit=('scorehit','mean'),cover=('cover','mean'),mcse_cover=('cover','sem'),
            width=('width','mean'),adjusted=('adjusted','mean'),mcse_adj=('adjusted','sem'),
            original=('pooled','mean'))
    z.to_csv(out/'summary_relocation.csv')
    print(z.round(4).to_string())
if __name__=='__main__': analyze()
