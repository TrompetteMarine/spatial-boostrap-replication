"""Calibrate and audit block covariance envelopes without treating months as iid."""
from pathlib import Path
import math
import sys
import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'results'
sys.path.insert(0,str(ROOT/'legacy'/'spatial'))
import field as base
S = base.S
DEN = 1-25*(S/base.H)**2

def la_data():
    states = pd.read_csv(ROOT/'data'/'CenPop2020_Mean_ST.txt',encoding='utf-8-sig')
    states = states[(states.STATEFP<=56) & ~states.STATEFP.isin([2,11,15])].copy()
    assert len(states)==48 and states.STATEFP.is_unique
    states['series'] = ['LASST%02d'%k+'0'*12+'3' for k in states.STATEFP]
    raw = pd.read_csv(ROOT/'data'/'la.data.3.AllStatesS',sep='\t',dtype=str)
    raw.columns = raw.columns.str.strip()
    raw['series'] = raw.series_id.str.strip()
    raw = raw.loc[raw.series.isin(states.series)&raw.period.str.strip().isin(
        ['M%02d'%j for j in range(1,13)])].copy()
    raw['ym'] = raw.year.astype(int)*100+raw.period.str.strip().str[1:].astype(int)
    a = raw.pivot(index='ym',columns='series',values='value').loc[197612:202412,states.series]
    assert len(a)==577 and a.iloc[0,0].strip()=='7.1'
    scores = np.diff(a.to_numpy(float),axis=0).reshape(48,12,48,1)
    assert np.isfinite(scores).all()
    lat,lon = np.radians(states.LATITUDE.to_numpy()),np.radians(states.LONGITUDE.to_numpy()+96)
    theta = np.radians(39.)
    k = 6371*np.sqrt(2/(1+np.sin(theta)*np.sin(lat)+np.cos(theta)*np.cos(lat)*np.cos(lon)))
    states['x'] = k*np.cos(lat)*np.sin(lon)
    states['y'] = k*(np.cos(theta)*np.sin(lat)-np.sin(theta)*np.cos(lat)*np.cos(lon))
    states.to_csv(OUT/'states.csv',index=False)
    return states, scores, range(1977,2025), ['Unemployment']

def weather():
    frame,X,ok = base.inputs(save=False)
    ix = frame.primary.to_numpy()
    assert ix.sum()==1092
    frame.loc[ix].to_csv(OUT/'network.csv',index=False)
    return frame.loc[ix], X[:,ix].transpose(2,3,1,0),range(1942,2021,2),['Temperature','Precipitation']

def prepare(provider):
    frame,M,years,names = provider()
    T,r,n,c = M.shape
    u,v,d = base.geometry(frame)
    W = np.zeros((T,c))
    tau,Y = [np.zeros((T,c,len(S))) for j in range(2)]
    kernels = np.stack([base.triple(u,v,s) for s in S])
    ks = np.stack([base.kernel(u,v,s) for s in [300,1200,4800]])
    ref = ks.sum(0)
    L = np.zeros_like(W)
    logs,details,matrix = [],[],[]
    for t,year in enumerate(years):
        X = M[t]
        whole = X.sum(1)
        V = whole.T@whole/(n*r)
        W[t] = np.diag(V)
        for i,name in enumerate(names):
            f = X[:,:,i]
            cov = (f.T@f)/(n*r)
            np.testing.assert_allclose(cov.sum(),W[t,i],atol=1.e-10)
            L[t,i] = max(1e-10,(ref*cov).sum())
            Y[t,i] = np.einsum('kij,ij->k',kernels,cov)
            for j,s in enumerate(S):
                tau[t,i,j] = np.abs(cov[d>s]).sum()
                bias = W[t,i]-Y[t,i,j]
                assert abs(bias)<=tau[t,i,j]/DEN[j]+1e-8
                np.testing.assert_allclose(kernels[j][d<=s],1,rtol=0,atol=2e-14)
                logs.append([year,name,n,s,W[t,i],Y[t,i,j],L[t,i],bias,tau[t,i,j]])
        if c==2:
            C = X[:,:,0].T@X[:,:,1]/(n*r)
            cross = (kernels[-1]*C).sum()
            estimate = np.diag(Y[t,:,-1])+np.array([[0.,cross],[cross,0.]])
            direct = sum(x.T@kernels[-1]@x for x in X)/(r*n)
            np.testing.assert_allclose(estimate,direct,rtol=1e-9,atol=1e-9)
            # Frobenius norm bound with all four covariance block entries
            B = np.sqrt(C**2+C.T**2+cov**2+(X[:,:,0].T@X[:,:,0]/(n*r))**2)
            limit = B[d>S[-1]].sum()/DEN[-1]
            err = np.linalg.norm(V-estimate)
            assert err<=limit+1e-8
            matrix.append([year,V[0,1],cross,err,limit,np.linalg.norm(V)])
    assert np.all(np.diff(tau,axis=-1)<=1e-10)
    if matrix:
        pd.DataFrame(matrix,columns=['end','cross','estimated','fro_error','bound','fro_reference']).to_csv(
            OUT/'matrix.csv',index=False,float_format='%.11g')
    return np.asarray(years),names,W,Y,L,tau,logs

def threshold(scores,level):
    # level as integer percentage avoids floating point boundary errors
    k = ((len(scores)+1)*level+99)//100
    return np.sort(scores)[k-1] if k<=len(scores) else np.inf

def fit(W,Y,L,tau):
    h = len(W)-20
    A = L[:,:,None]
    Z = (W[:,:,None]-Y)/A
    m = Z[:h].mean(0)
    sd = np.maximum(1e-10,np.sqrt(np.mean((Z[:h]-m)**2,axis=0)))
    a = np.maximum(1e-10,(tau[:h]/A[:h]).mean(0))
    signed = np.abs((Z-m)/sd)
    upper = tau/(a*A)
    scores = np.maximum(signed,upper).max((1,2))
    base = W/L
    wm = base[:h].mean(0)
    ws = np.maximum(1.e-10,base[:h].std(0))
    direct = np.abs((base-wm)/ws).max(1)
    return m,sd,a,scores,wm,ws,direct

def audit(panel,arr,normalize):
    years,names,W,Y,L,tau,_ = arr
    if not normalize:
        L = np.ones_like(W)
    m,sd,a,scores,wm,ws,direct = fit(W,Y,L,tau)
    results,channels = [],[]
    first = len(W)-20
    for scheme,level in [('masked',95),('later',90)]:
        run = range(first if scheme=='masked' else first+10,len(W))
        for t in run:
            cal = ([i for i in run if i!=t] if scheme=='masked' else list(range(first,first+10)))
            q = threshold(scores[cal],level)
            qw = threshold(direct[cal],level)
            scale = L[t,:,None]
            U = np.minimum.accumulate(q*a*scale,axis=1)
            lo = Y[t]+(m-q*sd)*scale
            hi = Y[t]+(m+q*sd)*scale
            abslo,abshi = Y[t]-U/DEN,Y[t]+U/DEN
            w = W[t]
            ash = (tau[t]<=U+1e-11).all(axis=1)
            ssh = ((lo<=w[:,None]+1.e-11)&(w[:,None]<=hi+1.e-11)).all(axis=1)
            joint = (ash & ssh).all()
            assert joint==bool(scores[t]<=q+1e-11)
            results.append([panel,normalize,scheme,years[t],q,scores[t],ash.all(),ssh.all(),joint,
                            bool(direct[t]<=qw),qw])
            for j,name in enumerate(names):
                for method,left,right in [
                    ('signed',lo[j].max(),hi[j].min()),
                    ('absolute',abslo[j].max(),abshi[j].min()),
                    ('joint',max(lo[j].max(),abslo[j].max()),min(hi[j].min(),abshi[j].min())),
                    ('direct',(wm[j]-qw*ws[j])*L[t,j],(wm[j]+qw*ws[j])*L[t,j])]:
                    left = max(0.,left)
                    gap = max(0.,left-w[j],w[j]-right)
                    channels.append([name,normalize,scheme,years[t],method,w[j],left,right,
                            max(0.,right-left),left>right,gap<1e-10,gap,ash[j],ssh[j],
                            abs(w[j]-Y[t,j,-1]),abs(w[j]-Y[t,j,-1]-m[j,-1]*L[t,j])])
    return results,channels

def run():
    logs,rows,channels = [],[],[]
    for panel,provider in [('NOAA',weather),('BLS',la_data)]:
        arr = prepare(provider)
        logs.extend(arr[-1])
        print(panel,'blocks',len(arr[0]),flush=True)
        for normalize in [True,False]:
            a,b = audit(panel,arr,normalize)
            rows.extend(a)
            channels.extend(b)
    def save(df,name):
        df.to_csv(OUT/(name+'.csv'),index=False,float_format='%.11g')
    save(pd.DataFrame(logs,columns='end name n s W T scale bias tau'.split()),'moments')
    J = pd.DataFrame(rows,columns='panel normalized scheme end cutoff score tail signed joint direct direct_q'.split())
    C = pd.DataFrame(channels,columns=('name normalized scheme end method W lo hi width empty hit gap tail signed '
        'raw_error corrected_error').split())
    save(J,'rank')
    save(C,'intervals')
    counts = J.groupby(['panel','normalized','scheme']).agg(
        N=('joint','size'),tail=('tail','sum'),signed=('signed','sum'),joint=('joint','sum'),direct=('direct','sum')).reset_index()
    assert (counts.loc[counts.scheme=='masked','joint']>=19).all()
    summ = C.groupby(['name','normalized','scheme','method']).agg(
        N=('W','size'),hit=('hit','sum'),empty=('empty','sum'),mean_W=('W','mean'),mean_width=('width','mean'),
        raw=('raw_error','mean'),corrected=('corrected_error','mean'),maxgap=('gap','max')).reset_index()
    summ['width_ratio'] = summ.mean_width/summ.mean_W
    save(summ,'historical')
    save(counts,'counts')
    print(counts.to_string(index=False))
    print(summ[summ.normalized].round(4).to_string(index=False))

if __name__=='__main__':
    run()
