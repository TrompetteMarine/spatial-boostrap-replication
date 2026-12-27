"""Estimators use only the observable arrays passed to them. Rows are sensors."""
import numpy as np
from model import GRID, PROBES, N, THRESH, basis, labels
K=7
TRI=np.triu_indices(K)
GP=basis(GRID)
PP=basis(PROBES)

def diff(a,g,w=None):
    if w is None:
        w=1.
    v=g*w
    u=(1-g)*w
    return (v/v.sum()-u/u.sum())@a

def change(o):
    return o['y'][:,6:].mean(1)-o['y'][:,:6].mean(1)

def ratio(o,w=None):
    g=o['g']
    return diff(change(o),g,w)/diff(o['d'],g,w)

def balance(o,group,tilt=False):
    """Equal mass per occupied tile. Tilt additionally uses a uniform source frame."""
    counts=np.bincount(group)
    b=np.clip(12*(o['s'].mean()-.5),-1.8,1.8) if tilt else 0.
    return 1./(counts[group]*(1+b*(o['s']-.5)))

def estimate(o,w=None):
    g,d,s,y=o['g'],o['d'],o['s'],o['y']
    b=basis(s)
    r=change(o)
    x=np.column_stack([np.ones(len(g)),s])
    if w is None: w=np.ones(len(g))
    v=w*g/(w@g)-w*(1.-g)/(w@(1.-g))
    mat=b.T@((d*v)[:,None]*b)
    beta=np.linalg.solve(mat,b.T@(r*v))
    lin=np.linalg.solve(x.T@((d*v)[:,None]*x),x.T@(v*r))
    fs=v@d
    eff=(v@r)/fs
    assert np.allclose((mat@beta).sum()/mat.sum(),eff)
    first=np.linalg.solve(b.T@(w[:,None]*b)/w.sum(),b.T@(v*d))
    rf=np.linalg.solve(b.T@(w[:,None]*b)/w.sum(),b.T@(v*r))
    pre=y[:,:6].mean(axis=1)
    post=y[:,6:].mean(axis=1)
    cdf=(v@((post[:,None]<=THRESH)*1.-(pre[:,None]<=THRESH)*1.))/fs
    return dict(fs=fs,rf=v@r,mean=eff,theta=GP@beta,
                linear=lin[0]+GRID*lin[1],first=GP@first,form=GP@rf,
                post=v@(y[:,6:]-pre[:,None])/fs,cdf=cdf,
                placebo=v@(y[:,3:6].mean(1)-y[:,:3].mean(1)),
                mineig=np.linalg.eigvalsh(mat)[0])

def suff(o):
    """Two arm-wise sets of sufficient statistics for exact re-estimation."""
    g,d,s=o['g'],o['d'],o['s']
    b=basis(s)
    r=change(o)
    one=np.column_stack([np.ones(g.size),d,r,b*r[:,None],
                         d[:,None]*b[:,TRI[0]]*b[:,TRI[1]]])
    return np.column_stack([g[:,None]*one,(1-g[:,None])*one])

def collapse(stats,idx,m):
    out=np.empty((m,stats.shape[1]))
    for j in range(stats.shape[1]):
        out[:,j]=np.bincount(idx,weights=stats[:,j],minlength=m)
    return out

def refit(a):
    al,be=np.split(a,2,axis=1)
    with np.errstate(divide='ignore',invalid='ignore'):
        v=al/al[:,[0]]-be/be[:,[0]]
        eff=v[:,2]/v[:,1]
    matrix=np.zeros((len(a),K,K))
    matrix[:,TRI[0],TRI[1]]=v[:,3+K:]
    matrix[:,TRI[1],TRI[0]]=v[:,3+K:]
    finite=np.isfinite(v).all(axis=1)
    mineig=np.full(len(a),np.nan)
    mineig[finite]=np.linalg.eigvalsh(matrix[finite])[:,0]
    valid=finite & (np.abs(mineig)>1.e-11)
    curve=np.full((len(a),len(PROBES)),np.nan)
    if np.any(valid):
        bb=np.linalg.solve(matrix[valid],v[valid,3:3+K,None])[:,:,0]
        curve[valid]=bb@PP.T
    eff[~np.isfinite(eff)]=np.nan
    return np.column_stack([eff,curve,v[:,1],v[:,2],mineig])

def pairs(stats,draws,rng):
    """Exactly m draws with replacement of the m rows, including empty blocks."""
    m=len(stats)
    out=[]
    for start in range(0,draws,100):
        b=min(100,draws-start)
        # One vectorized histogram per bootstrap batch.
        u=rng.integers(0,m,size=(b,m))
        u+=m*np.arange(b)[:,None]
        weights=np.bincount(u.ravel(),minlength=b*m).reshape(b,m)
        out.append(refit(weights.astype(float)@stats))
    return np.vstack(out)

def boot_report(z,truth,full):
    out={}
    for j,key in enumerate(('mean','p20','p50','p80')):
        v=z[:,j]
        lo,hi=np.nanquantile(v,[.025,.975])
        out.update({key+'_lo':lo,key+'_hi':hi,key+'_width':hi-lo,
                    key+'_cover':float(lo<=truth[j]<=hi),
                    key+'_source':float(lo<=full[j]<=hi),
                    key+'_se':np.nanstd(v,ddof=1)})
    out.update(fs_se=np.nanstd(z[:,4],ddof=1),rf_se=np.nanstd(z[:,5],ddof=1),
               nonpositive=np.mean(z[:,-1]<=0),failed=np.mean(~np.isfinite(z).all(axis=1)))
    out['pointwise']=np.mean([out[f'p{i}_cover'] for i in [20,50,80]])
    return out

def delete_pairs(o,stats,side,reps,rng):
    """Random toroidal windows compared with deletion of equally many sensors."""
    x,y=o['x'],o['col']
    n=len(x)
    tot=stats.sum(axis=0)
    # Only the scalar effect, first stage and reduced form are needed.
    small=stats[:,[0,1,2,stats.shape[1]//2,stats.shape[1]//2+1,stats.shape[1]//2+2]]
    tot=small.sum(0)
    def effect(v):
        z=v[1:3]/v[0]-v[4:]/v[3]
        return np.r_[z[1]/z[0],z]
    orig=effect(tot)
    loc,rnd,num=[],[],[]
    for _ in range(reps):
        a,b=rng.integers(N,size=2)
        ix=((x-a)%N<side)&((y-b)%N<side)
        k=ix.sum()
        j=rng.choice(n,size=k,replace=False)
        loc.append(effect(tot-small[ix].sum(axis=0))-orig)
        rnd.append(effect(tot-small[j].sum(axis=0))-orig)
        num.append(k)
    result={'removed':np.mean(num)}
    for nm,vs in [('spatial',loc),('random',rnd)]:
        for i,k in enumerate(['effect','fs','rf']):
            v=np.array(vs)[:,i]
            result[nm+'_'+k+'_ms']=np.mean(v**2)
            result[nm+'_'+k+'_mean']=np.mean(v)
    return result

def adjusted_draws(o,idx,m,draws,rng):
    """Resample learned blocks, keeping their labels fixed and refitting the tilt.
    Treat each copy as a distinct block with the original count. Also re-estimate
    the unweighted effect in the trend-violation experiment in the caller.
    """
    s=o['s']-.5
    k=np.bincount(idx,minlength=m)
    sk=np.bincount(idx,weights=s,minlength=m)
    g=o['g']
    per=np.column_stack([g,g*o['d'],g*change(o),1-g,(1-g)*o['d'],(1-g)*change(o)])
    per=per/k[idx,None]
    out=[]
    for start in range(0,draws,64):
        nr=min(64,draws-start)
        p=rng.multinomial(m,np.repeat(1./m,m),size=nr).astype(float)
        c=np.clip(12*(p@sk)/(p@k),-1.8,1.8)
        wt=p[:,idx]/(1.+s[None,:]*c[:,None])
        v=wt@per
        z=v[:,1:3]/v[:,[0]]-v[:,4:]/v[:,[3]]
        out.append(z[:,1]/z[:,0])
    return np.concatenate(out)
