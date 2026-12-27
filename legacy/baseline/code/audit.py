"""Regression tests. Execute after the simulation, summaries and scale runs."""
import os
for t in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[t]='1'
from pathlib import Path
import json
import numpy as np
import pandas as pd
from model import N, BASE, target, generate, select, labels, P,K,H,pi0,tau0,basis
from estimation import estimate, refit, suff, collapse, change, adjusted_draws,balance,ratio
from example import run_example
from scale import SCALES, CAND, fit, profile, scores
from run import one
ROOT=Path(__file__).resolve().parents[1]
O=ROOT/'output'
def close(x,y):
    np.testing.assert_allclose(x,y,atol=2.e-10,rtol=2.e-10)
def check():
    demo=json.loads((O/'demo.json').read_text())
    o,base,cal,guess=run_example()
    close(base['mean'],demo['scalar']['selected'])
    close(base['theta'],demo['curves']['theta'])
    close(cal['mean'],demo['scalar']['calibrated'])
    close(cal['cdf'],demo['curves']['cdf_cal'])
    g=o['g'];d=o['d']
    dr=change(o)
    va=(g==1);vb=(g==0)
    close((dr[va].mean()-dr[vb].mean())/(d[va].mean()-d[vb].mean()),base['mean'])
    print('PASS 1. Both CSV panels, direct Wald ratio, fitted spline and calibration.')
    for selected in (True,False):
        t1=target(selected,order=100); t2=target(selected,order=165)
        for k in t1: close(t1[k],t2[k])
    close(target(False)['mean'],(P*K)@H/(P@K)-.18125)
    for k in (0,1,2):
        s=np.linspace(0,1,3000)
        assert np.all((.12+pi0(s)*K[k]<1)&(pi0(s)*K[k]>0))
    close(basis(s).sum(1),1)
    print('PASS 2. Independent quadrature order, source formula, probabilities, basis.')
    stats=collapse(suff(o),guess,144)
    rng=np.random.default_rng(9072)
    for _ in range(10):
        ids=rng.integers(144,size=144)
        freq=np.bincount(ids,minlength=144)
        boot=refit(stats[ids].sum(axis=0,keepdims=True))[0]
        direct=estimate(o,freq[guess].astype(float))
        close(boot,np.r_[direct['mean'],direct['theta'][[20,50,80]],direct['fs'],direct['rf'],direct['mineig']])
    pp=np.random.default_rng(723)
    hot=pp.multinomial(144,np.repeat(1/144,144),size=3)
    z=adjusted_draws(o,guess,144,3,np.random.default_rng(723))
    for j,freq in enumerate(hot):
        ii=np.concatenate([np.where(guess==l)[0] for l in np.repeat(np.arange(144),freq)])
        gg=np.concatenate([np.repeat(t,(guess==l).sum()) for t,l in enumerate(np.repeat(np.arange(144),freq))])
        expanded=select(o,ii)
        close(z[j],ratio(expanded,balance(expanded,gg,True)))
    print('PASS 3. Sufficient statistics vs direct re-fits and expanded calibration draws.')
    h=scores(o); profile0=profile(h)
    close(h.sum(axis=(1,2)),0)
    for j,b in enumerate(SCALES):
        # Direct rolling sums with wrapping in each coordinate, no Fourier transforms.
        v=sum(np.roll(h,i,axis=1) for i in range(b))
        v=sum(np.roll(v,i,axis=2) for i in range(b))
        val=(v*v).mean(axis=(1,2))/b**2
        close(profile0[:,j],np.r_[val[:3],val[3:].sum()])
    for l in CAND:
        v=[]
        for b in SCALES:
            u=np.arange(-b+1,b)
            f=np.sum((1-np.abs(u)/b)*np.maximum(1-np.abs(u)/l,0))
            v.append(1+.15*(f**2-1)-(b/N)**2*(1+.15*(l*l-1)))
        assert fit(np.array([v]))[0][0]==l
    print('PASS 4. Every window sum vs Fourier profiles. All population widths recovered.')
    conf=json.loads((O/'configuration.json').read_text())
    reps,draws=conf['replications'],conf['bootstrap']
    m=pd.read_csv(O/'estimates.csv')
    b=pd.read_csv(O/'bootstrap.csv',dtype={'method':str})
    q=pd.read_csv(O/'scores.csv')
    assert len(m)==reps and len(b)==reps*9 and b.failed.sum()==0
    assert len(q)==(reps+5*conf['recovery_per_side'])*4
    assert np.isfinite(m.to_numpy()).all()
    rep=min(reps,37)
    a,bs,dl,vecs,_=one((rep,draws,conf['windows']))
    for k,v in a.items(): close(m.loc[m.rep==rep,k].iat[0],v)
    for row in bs:
        rec=b[(b.rep==rep)&(b.method==row['method'])].iloc[0]
        for k,v in row.items():
            if k!='method': close(v,rec[k])
    c=np.load(O/'curves.npz')
    for k,v in vecs.items(): close(v,c[k][rep-1])
    print(f'PASS 5. All stored scalar, curve and interval values regenerated for replication {rep}.')
    if reps==1200 and draws==999:
        np.testing.assert_allclose([m.selected.mean(),m.calibrated.mean(),m.blackout.mean(),m.violation.mean()],
                 [.326436,-.395218,.477895,.839187],atol=1.e-6)
        assert m.exact.sum()==1198 and m.adj_cover.sum()==1102
        b1=b.groupby('method').mean_cover.sum()
        assert tuple(b1.loc[['1','8','learned','oracle']].astype(int))==(763,1010,1126,1123)
        assert round((b.nonpositive*draws).sum())==23
        assert b[b.method=='learned'].mean_source.sum()==28
        sc=q[(q.design=='main')&(q.score=='spline')]
        assert sc.exact.sum()==610 and sc.near.sum()==939
        const=pd.read_csv(O/'constant.csv')
        assert len(const)==4800
        cn=const[(const.design=='constant')&(const.blocks=='learned')]
        assert cn.reject_zero.sum()==78
        assert const[const.design=='varying'].reject_zero.min()==1
        close(const[(const.design=='varying')&(const.blocks=='learned')].mean_cover,
              b[b.method=='learned'].mean_cover)
        mix=pd.read_csv(O/'relocation.csv')
        assert len(mix)==3000
        assert mix.groupby('rep').pooled.std().max()<1.e-12
        assert (mix[mix.frac==.25].template.sum()==462 and mix[mix.frac==.25].adjusted.mean()>0)
        root=pd.read_csv(O/'summary_losses.csv')
        t=root[root.method=='selected'].set_index('model')
        np.testing.assert_allclose(t.loc[['mean','linear','theta'],'rmise'],[.98692,.66089,.24573],atol=.00001)
        print('PASS 6. Headline estimates, coverage counts, errors, widths, stress experiment.')
    print('Audit complete.')
if __name__=='__main__': check()
