"""Frozen USHCN repeated-field experiment. See freeze/field.md. No network calls."""
import os
for lib in ["OPENBLAS","MKL","OMP","BLIS"]:os.environ[lib+"_NUM_THREADS"]="1"
from pathlib import Path
import math,tarfile,hashlib,time
import pandas as pd
import numpy as np
from scipy.linalg import solve, lstsq
P=Path(__file__).resolve().parent
D=P.parents[1]/'data'
S=np.array([50,100,200,400,800,1600])
H=12000.
METHODS=['independent','one','three','cut','graph']
def inputs(save=True):
    for line in (P/'field.receipt').read_text().splitlines()[2:]:
        h,name=line.split()
        assert hashlib.sha256((P.parents[1]/name).read_bytes()).hexdigest()==h
    rows=(D/'ushcn-v2.5-stations.txt').read_text(encoding="latin-1").splitlines()
    frame=pd.DataFrame([[s[:11],float(s[12:20]),float(s[21:30]),s[38:40]] for s in rows],
                       columns=['station','lat','lon','state'])
    index={k:i for i,k in enumerate(frame.station)}
    assert len(index)==len(rows)==1218
    Y=np.full((2,len(frame),80,12),np.nan)
    for channel,name in enumerate(['tavg','prcp']):
        used=set()
        with tarfile.open(D/(name+'.tar.gz'),'r:gz') as f:
            for file in f:
                if not file.isfile():continue
                assert file.name.startswith('./ushcn.v2.5.5.20261225/')
                sid=Path(file.name).name[:11]
                assert sid in index and sid not in used
                used.add(sid)
                for line in f.extractfile(file):
                    assert len(line.rstrip(b'\n\r'))==124 and line[:11].decode()==sid
                    t=int(line[12:16])-1941
                    if not 0<=t<80:continue
                    for m in range(12):
                        j=16+9*m
                        v=int(line[j:j+6])
                        if v==-9999 or line[j+6:j+7]==b'E' or line[j+7:j+8]!=b' ' or (channel and v<0):
                            continue
                        Y[channel,index[sid],t,m]=math.sqrt(v/10.) if channel else v/100.
        assert len(used)==1218
    i=index['USH00011084']
    assert np.isnan(Y[0,i,0,0]) and Y[0,i,0,1]==8.66 and np.isclose(Y[1,i,0,0]**2,47.)
    X=(Y[:,:,1::2]-Y[:,:,::2])/np.sqrt(2.)
    ok=np.isfinite(X).all(0)
    X=np.where(ok[None],X,0.)
    lat,lon=np.radians(frame.lat.to_numpy()),np.radians(frame.lon.to_numpy()+96)
    a=np.radians(39.)
    k=6371*np.sqrt(2/(1+np.sin(a)*np.sin(lat)+np.cos(a)*np.cos(lat)*np.cos(lon)))
    frame['x']=k*np.cos(lat)*np.sin(lon)
    frame['y']=k*(np.cos(a)*np.sin(lat)-np.sin(a)*np.cos(lat)*np.cos(lon))
    frame['development']=ok[:,:20].mean((1,2))
    frame['evaluation']=ok[:,20:].mean((1,2))
    frame['primary']=frame.development>=.90
    frame['sensitivity']=frame.primary & (frame.evaluation>=.90)
    if save: frame.to_csv(P/'stations.csv',index=False)
    return frame,X,ok

def geometry(df):
    u,v=[np.abs(np.subtract.outer(df[k].to_numpy(),df[k].to_numpy())) for k in ['x','y']]
    d=np.maximum(u,v)
    assert d.max()<H/2 and H/2>=3*S.max() and H**2>25*S.max()**2
    return u,v,d

def kernel(u,v,b):
    return np.maximum(1-u/b,0)*np.maximum(1-v/b,0)-(b/H)**2

def graph(permit):
    # Unsigned incidence normal equations. We never need the dense list of edges.
    n=len(permit)
    f=(~permit).astype(float)
    gram=f+np.diag(f.sum(1))
    try: z=solve(gram,np.ones(n),assume_a='pos')
    except np.linalg.LinAlgError: z=lstsq(gram,np.ones(n),cond=1e-12)[0]
    W=1.-n*f*(z[:,None]+z[None,:])
    err=np.max(abs(W.sum(1)))/n
    return W,err

def triple(u,v,s):
    return (kernel(u,v,s)/2 - 4*kernel(u,v,2*s) + 4.5*kernel(u,v,3*s))/(1-25*(s/H)**2)

def weights(geometry_info,out,design):
    u,v,d=geometry_info
    yield 'ref',0,np.ones_like(d)
    yield 'independent',0,np.eye(len(d))
    for s in S:
        W=triple(u,v,s)
        mask=d<=s
        np.testing.assert_allclose(W[mask],1.,atol=1.e-12,rtol=0.)
        assert np.max(np.abs(W-1))<=(1+1.e-12)/(1-25*(s/H)**2)
        yield 'one',s,kernel(u,v,3*s)
        yield 'three',s,W
        yield 'cut',s,mask.astype(float)
        G,e=graph(mask)
        out.append([design,s,len(d),mask.mean(),e,e<=1e-8])
        if e<=1.e-8:yield 'graph',s,G

def audit_small(X,geo):
    # Independently integrate the actual centred windows by partitioning origins at all breakpoints.
    coords=X[0]
    raw=X[1]
    u,v,d=geo
    n=len(coords)
    def axis(q,b):
        grid=np.unique(np.r_[0.,H,q,(q-b)%H])
        return (grid[1:]+grid[:-1])/2,np.diff(grid)
    for b in [100,200,300,800,1600,2400]:
        x,wx=axis(coords[:,0],b)
        y,wy=axis(coords[:,1],b)
        total=np.zeros((2,2))
        for i,t in enumerate(x):
            for j,a in enumerate(y):
                inside=((coords[:,0]-t)%H<b)&((coords[:,1]-a)%H<b)
                z=(inside.astype(float)-(b/H)**2)@raw
                total+=wx[i]*wy[j]*np.outer(z,z)
        direct=total/(b*b*n)
        analytic=raw.T@kernel(u,v,b)@raw/n
        np.testing.assert_allclose(direct,analytic,rtol=1.e-8,atol=1.e-8)
    print("Direct integration passed on",n,"irregular sites and six widths",flush=True)

def analyse():
    frame,X,ok=inputs()
    print("USHCN raw 2.5.5.20261225. Sites",len(frame),"eligible",frame.primary.sum(),"sensitivity",frame.sensitivity.sum(),flush=True)
    records=[]; graphs=[]; bounds=[]; observations=[]
    for design in ['primary','sensitivity']:
        ix=frame[design].to_numpy()
        n=ix.sum()
        assert n>=40
        f=frame.loc[ix]
        print(design,n,'states',f.state.nunique(),'fraction observed',f.development.mean(),f.evaluation.mean(),flush=True)
        M=X[:,ix].transpose(2,3,1,0).copy().reshape(40,12,n,2)
        geom=geometry(f)
        if design=='primary':
            small=f.iloc[np.linspace(0,n-1,13).astype(int)]
            test=X[:,small.index,0,0].T
            audit_small((small[['x','y']].to_numpy()+H/2,test),geometry(small))
        agg=M.sum(2)/np.sqrt(n)
        for t in range(40):
            for m in range(12):
                observations.append([design,1941+2*t,m+1,n,int(ok[ix,t,m].sum()),*agg[t,m]])
        # Early and late means in the temporal experiment, with no station centring.
        V=M.transpose(2,0,1,3).reshape(n,-1)
        for method,s,W in weights(geom,graphs,design):
            prod=(W@V).reshape(n,40,12,2)
            vals=np.einsum("tqic,itqd->tcd",M,prod,optimize=True)/(12*n)
            np.testing.assert_allclose(vals[:,0,1],vals[:,1,0],atol=1.e-8,rtol=1.e-8)
            if method=='ref':
                target=np.einsum('tmi,tmj->tij',agg,agg)/12
                np.testing.assert_allclose(vals,target,rtol=1.e-8,atol=1.e-8)
            for t,Q in enumerate(vals):
                records.append([design,1941+2*t,method,s,Q[0,0],Q[0,1],Q[1,1]])
        for t in [0,20]:
            for a,b in [(0,0),(0,1),(1,1)]:
                A=M[t:t+20,:,:,a].reshape(-1,n)
                B=M[t:t+20,:,:,b].reshape(-1,n)
                cov=(A.T@B)/(n*len(A))
                for s in S:
                    diff=(cov*(triple(*geom[:2],s)-1)).sum()
                    tau=np.abs(cov[geom[2]>s]).sum()
                    lim=tau/(1-25*(s/H)**2)
                    assert abs(diff)<=lim+1e-8
                    bounds.append([design,1941+2*t,a,b,s,diff,tau,lim])
    pd.DataFrame(observations,columns='design year month n retained t p'.split()).to_csv(P/'sums.csv',index=False)
    pd.DataFrame(graphs,columns='design s n permitted_fraction residual feasible'.split()).to_csv(P/'graph_status.csv',index=False)
    pd.DataFrame(bounds,columns='design year a b s bias tau limit'.split()).to_csv(P/'tails.csv',index=False)
    pd.DataFrame(records,columns='design year method s T TP P'.split()).to_csv(P/'blocks.csv',index=False)

def report():
    blocks=pd.read_csv(P/'blocks.csv')
    sums=pd.read_csv(P/'sums.csv')
    data=[]; detail=[]; locations=[]
    cols=['T','TP','P']
    for design,g in blocks.groupby('design'):
        def moments(minyear,maxyear):
            return g.query('@minyear<=year<=@maxyear').groupby(['method','s'])[cols].mean()
        train=moments(1941,1980)
        test=moments(1981,2020)
        h=train.loc['ref',0].to_numpy()
        u=test.loc['ref',0].to_numpy()
        sv=np.array([h[0],np.sqrt(h[0]*h[2]/2),h[2]])
        def err(x,y):return np.linalg.norm((x-y)/sv)
        for period,d,z in [('train',train,h),('test',test,u)]:
            v=sums[(sums.design==design)&((sums.year<1981)==(period=='train'))][['t','p']].values
            locations.append([design,period,*v.mean(0),*v.var(0),*z])
            for (method,s),r in d.iterrows():
                detail.append([design,period,method,s,*r,r['T']/z[0],
                               r['P']/z[2],err(r.to_numpy(),z),np.any(r[['T','P']]<=0)])
        for method in METHODS+['historical']:
            for target,k in [('T',0),('P',2),('matrix',1)]:
                if method=='historical':scale=0
                else:
                    if method not in train.index.get_level_values(0):continue
                    cal=train.loc[method]
                    loss=cal.apply(lambda r:err(r.to_numpy(),h) if k==1 else abs(r.iloc[k]/h[k]-1),axis=1)
                    scale=int(loss.idxmin())
                def get(d):
                    return h if method=='historical' else d.loc[method,scale].to_numpy()
                def result(d):
                    ref=d.loc['ref',0].to_numpy()
                    return err(get(d),ref) if k==1 else get(d)[k]/ref[k]
                val=get(test)
                dec=[result(moments(i,i+9)) for i in [1981,1991,2001,2011]]
                data.append([design,target,method,scale,result(train),result(test),*dec,*val])
    pd.DataFrame(locations,columns='design period mean_t mean_p centred_t centred_p T TP P'.split()).to_csv(P/'references.csv',index=False)
    pd.DataFrame(detail,columns='design period method s T TP P ratioT ratioP matrix_error nonpositive'.split()).to_csv(P/'by_scale.csv',index=False)
    out=pd.DataFrame(data,columns='design target method s development evaluation d1981 d1991 d2001 d2011 T TP P'.split())
    out.to_csv(P/'evaluation.csv',index=False)
    print(out[out.design=='primary'].iloc[:,:10].round(4).to_string(index=False),flush=True)
    print('PASS design, matrix, support and reference checks',flush=True)
if __name__=='__main__':
    analyse()
    report()
