"""Tests of the implied laws, scalar implementation and recorded diagnostics."""
import itertools
from pathlib import Path
import sys
import numpy as np
from scipy.integrate import quad
from scipy.special import k0e
import pandas as pd
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from gaussian import lower_factor,grid,roots,absolute_envelope,paired,readings,OUT
from history import threshold

def validate():
    for k,beta in [(1,.01),(48,.025/12),(64,.05/8),(256,.05/8)]:
        q,u = lower_factor(k,beta)
        exact = quad(lambda z: np.sqrt(2/np.pi)*np.exp(-z*z/2)/np.sqrt(1+2*u*z*z),0,np.inf,
                     epsabs=1e-14,epsrel=1e-12)[0]
        np.testing.assert_allclose(exact,k0e(.125/u)/np.sqrt(4*np.pi*u),rtol=1e-10)
        np.testing.assert_allclose(k*(np.log(exact)+u*q),np.log(beta),atol=2e-9)
    rng = np.random.default_rng(42)
    H,Q,w,G,E = grid()
    n = H*H
    x = rng.normal(size=(6,1,H,H))
    data = x[:,0]
    direct = []
    for side in [1,2,3,2,4,6]:
        totals = sum(np.roll(data,(i,j),axis=(-2,-1)) for i in range(side) for j in range(side))
        direct.append(np.var(totals,axis=(-2,-1))/side**2)
    np.testing.assert_allclose(readings(x,Q)[:,0],np.stack(direct,axis=-1),atol=2.e-13)
    np.testing.assert_allclose(readings(x+7,Q),readings(x,Q),atol=1.e-11)
    np.testing.assert_allclose(readings(x,E+G)[:,0],np.repeat((data.sum((1,2))**2/n)[:,None],2,axis=1),
                               atol=1e-12)
    tile = rng.normal(size=(6,1,H//2,H//2)).repeat(2,2).repeat(2,3)
    tilebase = np.eye(n//4).reshape(-1,1,H//2,H//2).repeat(2,2).repeat(2,3)
    np.testing.assert_allclose(readings(tilebase,E).sum((0,1)),np.zeros(2),atol=1e-12)
    np.testing.assert_allclose(readings(tilebase,G).sum((0,1)),np.full(2,4.),atol=1e-12)
    # An individual tile realization need not have zero signed error.
    assert abs(readings(tile,E)).max()>1e-3
    x = rng.normal(size=(32,8))
    x[:,2] = -x[:,3]
    D = np.abs(np.subtract.outer(np.arange(8),np.arange(8)))
    widths = [0,2,5,7]
    budget = [.4,2.,.1,0.]
    a,b = roots(32,56)
    slow = []
    for s,delta in zip(widths,budget):
        total = 0.
        for i,j in zip(*np.where(D>s)):
            p = np.mean((x[:,i]+x[:,j])**2)
            v = np.mean((x[:,i]-x[:,j])**2)
            total += max(abs(p/b-v/a),abs(p/a-v/b))/4
        slow.append(total/8+delta)
    np.testing.assert_allclose(absolute_envelope(x,D,widths,budget),np.minimum.accumulate(slow))
    assert np.all(paired(np.zeros((2,5,3)),3)[1]==0.)
    assert np.isinf(threshold([0]*18,95)) and threshold([0]*19,95)==0
    for N in range(2,7):
        for v in itertools.product(range(3),repeat=N):
            for level in [50,70,95]:
                missed = sum(x>threshold(v[:i]+v[i+1:],level) for i,x in enumerate(v))
                assert missed*100<=(100-level)*N
    g = pd.read_csv(OUT/'gaussian.csv')
    r = pd.read_csv(OUT/'irregular.csv')
    assert len(g)==48 and (g.B==2000).all() and len(r)==12 and (r.B==1500).all()
    for prefix,file,keys in [('gaussian','draws',['m','scenario','method','report']),
                             ('irregular','irregular_draws',['m','law','method'])]:
        raw = pd.read_csv(OUT/(file+'.csv.gz'))
        reference = pd.read_csv(OUT/(prefix+'.csv')).set_index(keys).sort_index()
        redo = raw.groupby(keys).agg(hit=('hit','mean'),width=('length','mean'),empty=('empty','mean'))
        assert reference.index.equals(redo.index)
        np.testing.assert_allclose(redo.values,reference[list(redo.columns)].values,rtol=2.e-9,atol=2.e-11)
    print('PASS rank ties, boundaries, Laplace integral, paired zero, FFT, tile shift, pair bounds and summaries')
if __name__=='__main__':
    validate()
