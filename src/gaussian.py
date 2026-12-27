"""Finite-sample procedures for replicated Gaussian fields and a full-grid experiment."""
import numpy as np
import pandas as pd
from scipy.special import k0e
from scipy.optimize import brentq
from scipy.stats import chi2
from pathlib import Path
from functools import lru_cache

OUT = Path(__file__).resolve().parents[1] / 'results'
ALPHA = .05

@lru_cache(None)
def roots(m, count, alpha=ALPHA):
    """Simultaneous chi-square Chernoff factors, including singular PSD releases."""
    z = 2*np.log(2*count/alpha)/m
    f = lambda y: np.expm1(y)-y-z
    return np.exp([brentq(f,-z-2,0),brentq(f,0,np.log(3*z+5))])

def absolute_envelope(x, distance, widths, drift, alpha=ALPHA):
    """x has shape (replicates, sites). Include both directions of every remote pair."""
    m,n = x.shape
    c = x.T@x/m
    ii,jj = np.triu_indices(n,1)
    a,b = roots(m,2*len(ii),alpha)
    diag = c.diagonal()[ii]+c.diagonal()[jj]
    p,q = diag+2*c[ii,jj],diag-2*c[ii,jj]
    bounds = np.maximum(abs(p/b-q/a),abs(p/a-q/b))/4
    tau = [2*bounds[distance[ii,jj]>s].sum()/n for s in widths]
    assert np.all(np.diff(widths)>=0) and np.all(np.array(drift)>=0)
    return np.minimum.accumulate(np.array(tau)+drift)

@lru_cache(None)
def lower_factor(k, beta):
    # For one product of standard normals L(u)=exp(z) K0(z) / sqrt(4 pi u), z=1/(8u).
    # All choices are deterministic. No optimization on observed squared differences.
    u = np.exp(np.linspace(-18,60,7801))
    L = k0e(.125/u)/np.sqrt(4*np.pi*u)
    lower = (np.log(beta)/k-np.log(L))/u
    i = lower.argmax()
    assert 0<lower[i]<1 and L[i]>0
    return lower[i],u[i]

def paired(y, count, alpha=ALPHA):
    """Observations indexed by simulation, field and width. Return centres and radii."""
    m = y.shape[1]
    k = m//2
    beta = alpha/(2*count)
    z = np.log(2/beta)
    q,u = lower_factor(k,beta)
    S = np.sqrt(np.mean(((y[:,:2*k:2]-y[:,1:2*k:2])/2)**2,axis=1))
    return y.mean(axis=1), 2*(np.sqrt(z/m)+z/m)*S/np.sqrt(q)

def grid():
    # Orthogonal FFT. Eigenvalues are the unnormalised FFT of a kernel's first row.
    H = 12
    n = H**2
    u,v = np.indices((H,H))
    u,v = np.minimum(u,H-u),np.minimum(v,H-v)
    def K(b):
        row = (np.maximum(1-u/b,0)*np.maximum(1-v/b,0)-(b/H)**2)/n
        z = np.fft.fft2(row)
        assert np.max(abs(z.imag))<1e-14 and z.real.min()>-1e-14 and abs(z[0,0])<1e-14
        return z.real.ravel()
    Q = np.stack([K(w) for s in (1,2) for w in (s,2*s,3*s)])
    weights = np.array([.5,-4.,4.5])[None,:]/(1-25*(np.array([1.,2.])[:,None]/H)**2)
    G = np.einsum('jk,jkl->jl',weights,Q.reshape(2,3,n))
    P = np.eye(1,n)
    E = P-G
    assert np.allclose(G.sum(axis=1),1) and np.allclose(G[:,0],0)
    return H,Q,weights,G,E

def readings(x, mat):
    a = np.fft.fft2(x,norm='ortho')
    energy = (a.real**2+a.imag**2).reshape(*x.shape[:2],-1)
    return energy@mat.T

def primitive(v, weights, a, b):
    # Sign reversal for every negative coefficient
    l = (v*np.where(weights>0,weights/b,weights/a)).sum(axis=-1)
    h = (v*np.where(weights>0,weights/a,weights/b)).sum(axis=-1)
    return l,h

def batch(rng, size, m):
    H,Q,w,G,E = grid()
    A = np.vstack([np.maximum(E,0),np.maximum(-E,0),np.eye(1,H*H)])
    T = np.vstack([Q,G])
    def draw():
        noise = rng.normal(size=(size,m,H,H))*np.sqrt(.5)
        return noise + rng.normal(size=(size,m,1,1))*(np.sqrt(1.5)/H)
    src = readings(draw(),A)
    yA = src[:,:,:2]-src[:,:,2:4]
    aA,rA = paired(yA,4)
    sa = src.mean(axis=1)
    # All four auxiliary and six target PSD entries share one allocation.
    a,b = roots(m,10)
    lA,hA = sa[:,:2]/b-sa[:,2:4]/a,sa[:,:2]/a-sa[:,2:4]/b
    wl,wu = m*sa[:,4:]/chi2.ppf(.975,m),m*sa[:,4:]/chi2.ppf(.025,m)
    x = draw()
    tile = rng.normal(size=(size,m,H//2,H//2)).repeat(2,2).repeat(2,3)
    records = []
    def report(scenario,method,truth,budget,lo,hi):
        l = np.maximum(0.,lo)
        for key,L,U in [('first',l[:,0],hi[:,0]),('all',l.max(1),hi.min(1))]:
            records.append(pd.DataFrame(dict(m=m,scenario=scenario,method=method,
                truth=truth,budget=budget,report=key,hit=(L<=truth)&(truth<=U),
                length=np.maximum(U-L,0.),empty=L>U,
                gap=np.maximum.reduce([L-truth,truth-U,np.zeros_like(L)]))))
    for case,z in [('same',x),('local',x+tile)]:
        rel = readings(z,T)
        yt = rel[:,:,6:]
        aT,rT = paired(yt,4)
        lT,hT = primitive(rel[:,:,:6].mean(1).reshape(size,2,3),w,a,b)
        cases = [('local',6.,0.)] if case=='local' else [
            ('same',2.,0.),('far_ignored',5.,0.),('far_allowed',5.,3.)]
        # The far shift adds an independent constant across sites. The entire profile
        # is identical pathwise, so no additional draw is needed.
        for scenario,truth,d in cases:
            report(scenario,'paired',truth,d,aA+aT-rA-rT-d,aA+aT+rA+rT+d)
            report(scenario,'primitive',truth,d,lA+lT-d,hA+hT+d)
            report(scenario,'source_only',truth,0.,wl,wu)
    return pd.concat(records,ignore_index=True)

def simulate(B=2000):
    rng = np.random.default_rng(260326)
    rows = []
    for m in (128,512):
        assert B%20==0
        for j in range(0,B,20):
            rows.append(batch(rng,20,m))
        print('Completed',B,'draws at m =',m,flush=True)
    data = pd.concat(rows,ignore_index=True)
    keys = ['m','scenario','method','report','truth','budget']
    data['draw'] = data.groupby(keys).cumcount()
    data.to_csv(OUT/'draws.csv.gz',index=False,float_format='%.11g',
                compression={'method':'gzip','mtime':0})
    out = data.groupby(keys).agg(B=('hit','size'),hit=('hit','mean'),
            width=('length','mean'),se_width=('length','sem'),
            empty=('empty','mean'),mean_shortfall=('gap','mean')).reset_index()
    out['se_hit'] = np.sqrt(out.hit*(1-out.hit)/out.B)
    out.to_csv(OUT/'gaussian.csv',index=False,float_format='%.11g')
    print(out[out.report.eq('all')].round(4).to_string(index=False),flush=True)
    costs = []
    for m in (128,512,2048):
        for n in (144,1092):
            a,b = roots(m,n*(n-1))
            costs.append([m,n,a,b,(1/a-1/b)*(n-1)/2,*lower_factor(m//2,ALPHA/8)])
    pd.DataFrame(costs,columns=['m','n','a','b','cost_all_off_diagonal','q','u']).to_csv(
        OUT/'constants.csv',index=False,float_format='%.11g')

if __name__=='__main__':
    simulate()
