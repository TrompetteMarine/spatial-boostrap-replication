"""Parametric coverage experiment using the locations of the 48-state panel only."""
import numpy as np
import pandas as pd
from gaussian import absolute_envelope,paired,OUT
from history import la_data,base,S,DEN

def simulate(B=1500):
    frame,*_ = la_data()
    n = len(frame)
    u,v,d = base.geometry(frame)
    G = np.stack([base.triple(u,v,s)/n for s in S])
    H = 1/n-G
    rng = np.random.default_rng(26122603)
    laws = {'white':np.eye(n),'decay':.5*np.eye(n)+.5*np.exp(-(u+v)/900)}
    rows = []
    for name,cov in laws.items():
        truth = cov.sum()/n
        err = np.einsum('ijk,jk->i',H,cov)
        tau = np.array([cov[d>s].sum()/n for s in S])
        assert np.all(cov>=0) and np.all(abs(err)<=tau/DEN+1e-10)
    for m in (96,512):
        for start in range(0,B,25):
            zA,zT = rng.normal(size=(25,m,n)),rng.normal(size=(25,512,n))
            for name,cov in laws.items():
                root = np.linalg.cholesky(cov)
                X,Y = zA@root.T,zT@root.T
                truth = cov.sum()/n
                tau = np.array([np.abs(cov[d>s]).sum()/n for s in S])
                U = np.stack([absolute_envelope(x,d,S,np.zeros(len(S)),.025) for x in X])
                def quad(Z,K):
                    return np.stack([((Z@a)*Z).sum(axis=2) for a in K],axis=-1)
                a,ra = paired(quad(X,H),len(S),.025)
                t,rt = paired(quad(Y,G),len(S),.025)
                for method,center,radius in [('absolute',t,rt+U/DEN),
                                            ('paired',a+t,ra+rt),('omit_aux_error',a+t,rt)]:
                    lo = np.maximum(0,(center-radius).max(1))
                    hi = (center+radius).min(1)
                    rows.append(pd.DataFrame(dict(m=m,law=name,method=method,truth=truth,
                        draw=np.arange(25)+start,hit=(lo<=truth)&(truth<=hi),
                        length=np.maximum(0.,hi-lo),empty=lo>hi,
                        tail=(tau<=U).all(1),tau1600=tau[-1],U1600=U[:,-1])))
        print('Irregular design complete',m,flush=True)
    data = pd.concat(rows,ignore_index=True)
    data.to_csv(OUT/'irregular_draws.csv.gz',index=False,float_format='%.11g',
                compression={'method':'gzip','mtime':0})
    out = data.groupby(['m','law','method','truth']).agg(B=('hit','size'),
        hit=('hit','mean'),width=('length','mean'),se_width=('length','sem'),
        empty=('empty','mean'),tail=('tail','mean'),tau1600=('tau1600','mean'),
        U1600=('U1600','mean')).reset_index()
    out['se_hit'] = np.sqrt(out.hit*(1-out.hit)/out.B)
    out.to_csv(OUT/'irregular.csv',index=False,float_format='%.11g')
    print(out.round(5).to_string(index=False))
if __name__=='__main__':
    simulate()
