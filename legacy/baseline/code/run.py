"""Monte Carlo runner. Replication 0 is a separate, fixed demonstration panel."""
import os
for t in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[t]='1'
import json,time,sys,platform,argparse
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import pandas as pd
import scipy
from model import (E,A,N,F,GRID,THRESH,TIMES,PROBES,SIDES,BASE,BAD,generate,select,
                   target,labels,discover)
from estimation import (suff,pairs,collapse,estimate,balance,ratio,refit,boot_report,
                        delete_pairs,diff,change,adjusted_draws)
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'output'
POP=target(False)
SEL=target(True)
def small_truth(t):
    return np.r_[t['mean'],t['theta'][[20,50,80]]]
def jsonify(d):
    return {k:np.asarray(v).tolist() for k,v in d.items()}

def one(args):
    rep,draws,ndel=args
    obs,h=generate(rep)
    sel=h['selected']
    o=select(obs,sel)
    n=len(o['g'])
    x,y=o['x'],o['col']
    c=h['c'][sel]
    z=o['y'][:,:6].mean(1)
    disc=discover(x,y,z)
    weak=discover(x,y,z-h['signal'][sel])
    l,dx,dy,score=disc
    guess=labels(x,y,l,dx,dy)
    t0=(h['side'],*h['offset'])
    bal=balance(o,guess)
    adj=balance(o,guess,True)
    obs_truth=estimate(o)
    mc=dict(rep=rep,nA=int(o['g'].sum()),nB=int(n-o['g'].sum()),lhat=l,
            exact=int(disc[:3]==t0),weakexact=int(weak[:3]==t0),weakside=weak[0],
            corr=disc[-1],weakcorr=weak[-1],empty=(N//h['side'])**2-len(np.unique(c)),
            fs=obs_truth['fs'],rf=obs_truth['rf'],selected=obs_truth['mean'],
            placebo=obs_truth['placebo'],mineig=obs_truth['mineig'],
            ignorable=ratio(select(obs,h['random'])),census=ratio(obs),
            oracle=ratio(o,1/h['r'][sel]),tile=ratio(o,bal),
            marginal=ratio(o,1/(.7+.3*o['s'])),
            violation=obs_truth['mean']+BAD*diff(h['q'][sel],o['g'])/obs_truth['fs'])
    adj_fit=estimate(o,adj)
    mc['calibrated']=adj_fit['mean']
    # Completely missing type 2. Truth is unchanged in the original frame.
    cut=select(obs,sel&(h['h']!=2))
    dd=discover(cut['x'],cut['col'],cut['y'][:,:6].mean(1))
    cw=balance(cut,labels(cut['x'],cut['col'],*dd[:3]),True)
    mc['blackout']=ratio(cut,cw)
    mc['blackout_exact']=int(dd[:3]==t0)
    for k,j in [('selected',obs_truth),('calibrated',adj_fit)]:
        tr=SEL if k=='selected' else POP
        for model in ['mean','linear','theta']:
            mc[k+'_ise_'+model]=np.mean((j[model]-tr['theta'])**2)
        mc[k+'_ise_first']=np.mean((j['first']-tr['first'])**2)
        mc[k+'_ise_form']=np.mean((j['form']-tr['theta']*tr['first'])**2)
    for key in ['selected','calibrated','tile','oracle','ignorable','violation','blackout']:
        mc[key+'_positive']=float(mc[key]>0)
    stats=suff(o)
    assert np.allclose(refit(stats.sum(axis=0,keepdims=True))[0,:4],
                       small_truth(obs_truth),atol=1.e-9)
    cboot=adjusted_draws(o,guess,(N//l)**2,draws,np.random.default_rng([BASE,rep,10]))
    mc['adj_lo'],mc['adj_hi']=np.quantile(cboot,[.025,.975])
    mc['adj_cover']=float(mc['adj_lo']<=POP['mean']<=mc['adj_hi'])
    mc['adj_width']=mc['adj_hi']-mc['adj_lo']
    bres=[]
    deletion=[]
    raw=[]
    for j,key in enumerate([str(s) for s in SIDES]+['learned','oracle']):
        rng=np.random.default_rng([BASE,rep,11,j])
        if key=='learned':
            a=collapse(stats,guess,(N//l)**2)
        elif key=='oracle':
            a=collapse(stats,c,(N//h['side'])**2)
        elif key=='1':
            a=stats
        else:
            side=int(key)
            a=collapse(stats,labels(x,y,side,0,0),(N//side)**2)
        bs=pairs(a,draws,rng)
        row=boot_report(bs,small_truth(SEL),small_truth(POP))
        bres.append(dict(rep=rep,method=key,blocks=len(a),**row))
        if not rep:
            raw.append(pd.DataFrame(bs,columns=['effect','at20','at50','at80','fs','rf','mineig']).assign(method=key))
    for j,l0 in enumerate([2,4,8,12,16,24]):
        rng=np.random.default_rng([BASE,rep,12,j])
        deletion.append(dict(rep=rep,side=l0,**delete_pairs(o,stats,l0,ndel,rng)))
    vectors={}
    for name in ['theta','first','linear','form','cdf','post']:
        vectors[name]=obs_truth[name]
        vectors[name+'_cal']=adj_fit[name]
    return (mc,bres,deletion,vectors,
            pd.concat(raw,ignore_index=True) if raw else None)

def stress(arg):
    rep,side=arg
    ob,h=generate(rep+side*100000,side)
    sel=h['selected']
    o=select(ob,sel)
    pre=o['y'][:,:6].mean(1)
    c=h['c'][sel]
    tag=(side,*h['offset'])
    rows=[]
    for strength in [0.,.25,.5,1.]:
        level=pre-(1-strength)*h['signal'][sel]
        d=discover(o['x'],o['col'],level)
        w=balance(o,labels(o['x'],o['col'],*d[:3]),True)
        rows.append(dict(rep=rep,side=side,strength=strength,exact=int(d[:3]==tag),
                        side_only=int(d[0]==side),chosen=d[0],corr=d[3],
                        empty=1-len(np.unique(c))/(N//side)**2,
                        calibrated=ratio(o,w),selected=ratio(o)))
    return rows

def save_example(out):
    obs,h=generate()
    root=out.parent/'data'
    root.mkdir(exist_ok=True,parents=True)
    mask=h['selected']
    ids=np.arange(N*N)
    for i,group in enumerate(['B','A']):
        ix=mask&(obs['g']==i)
        n=ix.sum()
        d=dict(id=np.repeat(ids[ix],12),row=np.repeat(obs['x'][ix],12),
               col=np.repeat(obs['col'][ix],12),arm=group,time=np.tile(TIMES,n),
               s=np.repeat(obs['s'][ix],12),
               D=(obs['d'][ix,None]*(TIMES>=0)).astype(int).ravel(),
               Y=obs['y'][ix].ravel())
        pd.DataFrame(d).to_csv(root/f'panel_{group}.csv.gz',index=False,
                               compression={'method':'gzip','mtime':0},float_format='%.14g')
    frame=pd.DataFrame(dict(id=ids,row=obs['x'],col=obs['col'],s=obs['s'],
                            G=obs['g'].astype(int),R=mask*1,cluster=h['c'],type=h['h'],
                            inclusion=h['r'],complier=h['complier']*1,tau=h['tau'],
                            untreated_post=h['y0'][:,6:].mean(1)))
    frame.to_csv(root/'audit_truth.csv.gz',index=False,compression={'method':'gzip','mtime':0},
                 float_format='%.14g')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--reps',type=int,default=1200)
    p.add_argument('--draws',type=int,default=999)
    p.add_argument('--deletions',type=int,default=64)
    p.add_argument('--stress',type=int,default=400)
    p.add_argument('--workers',type=int,default=5)
    p.add_argument('--out',type=Path,default=OUT)
    a=p.parse_args()
    out=a.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    cfg=dict(seed=BASE,replications=a.reps,bootstrap=a.draws,windows=a.deletions,
             recovery_per_side=a.stress,python=platform.python_version(),numpy=np.__version__,
             scipy=scipy.__version__,pandas=pd.__version__)
    (out/'configuration.json').write_text(json.dumps(cfg,indent=2))
    (out/'targets.json').write_text(json.dumps(dict(source=jsonify(POP),selected=jsonify(SEL)),indent=2))
    save_example(out)
    start=time.time()
    demo=one((0,a.draws,a.deletions))
    demo[-1].to_csv(out/'demo_draws.csv.gz',index=False,compression={'method':'gzip','mtime':0})
    pd.DataFrame(demo[1]).to_csv(out/'demo_boot.csv',index=False)
    (out/'demo.json').write_text(json.dumps(dict(scalar=jsonify(demo[0]),curves=jsonify(demo[3])),indent=2))
    print('demo',demo[0],round(time.time()-start,1),flush=True)
    with ProcessPoolExecutor(max_workers=a.workers) as pool:
        args=[(i,a.draws,a.deletions) for i in range(1,a.reps+1)]
        rows=[]; bt=[]; dl=[]; vecs=[]
        for i,r in enumerate(pool.map(one,args,chunksize=2),1):
            rows.append(r[0]); bt.extend(r[1]); dl.extend(r[2]); vecs.append(r[3])
            if i%50==0: print('main',i,round(time.time()-start,1),flush=True)
        for k,r in [('estimates',rows),('bootstrap',bt),('deletions',dl)]:
            pd.DataFrame(r).to_csv(out/(k+'.csv'),index=False)
        np.savez_compressed(out/'curves.npz',**{k:np.stack([v[k] for v in vecs]) for k in vecs[0]})
        tasks=[(i,side) for side in [4,6,8,12,16] for i in range(1,a.stress+1)]
        stress_res=[z for r in pool.map(stress,tasks,chunksize=4) for z in r]
        pd.DataFrame(stress_res).to_csv(out/'stress.csv',index=False)
    print('done',round(time.time()-start,1),flush=True)
if __name__=='__main__': main()
