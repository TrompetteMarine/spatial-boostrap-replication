"""New diagnostics run after the historical study, see freeze/stress.md."""
import field as base
from field import P
import numpy as np
from scipy.linalg import eigvalsh
import pandas as pd

def real():
    f,X,ok=base.inputs()
    train=f.primary.to_numpy()
    n=train.sum()
    u,v,d=base.geometry(f.loc[train])
    s=1600
    assert d.max()<5000
    held=pd.read_csv(P/'by_scale.csv')
    held=held.query("design=='primary' and period=='test' and s==1600 and method=='three'").iloc[0]
    pad=[];timeerr=[];shell=[]
    for c,col in enumerate(['T','P']):
        Y=X[c,train,20:].reshape(n,-1)
        cov=(Y@Y.T)/(n*240)
        truth=np.sum(cov)
        actual=Y.sum(0)**2/n
        np.testing.assert_allclose(actual.mean(),truth)
        L=base.triple(u,v,s)*(1-25*(s/12000)**2)+25*(s/12000)**2
        for H in (10000,12000,16000,24000):
            r=25*(s/H)**2
            val=np.sum(cov*(L-r))
            pad.append([col,H,r,val/(1-r)/truth,val/truth,np.sum(cov*L)/truth])
        T=base.triple(u,v,s)
        np.testing.assert_allclose(np.sum(cov*T),held[col],rtol=0,atol=1.e-8)
        for k,region in enumerate([(d<=s),(d>s)&(d<=2*s),(d>2*s)&(d<=3*s),d>3*s]):
            z=(T[region]-1)*cov[region]
            shell.append([col,k,region.sum(),np.sum(z),np.sum(np.abs(z)),np.sum(z)/truth])
        for method,W in [('three',T),('one',base.kernel(u,v,3*s)),('cut',(d<=s).astype(float))]:
            pred=np.sum((W@Y)*Y,axis=0)/n
            for months in [1,12,60,240]:
                diff=(pred-actual).reshape(-1,months).mean(1)
                timeerr.append([col,method,months,np.mean(np.abs(diff))/truth,
                                np.sqrt((diff**2).mean())/truth,np.mean(pred<=0)])
    for name,val,columns in [('padding',pad,'channel H correction calibrated numerator uncentred'),
                        ('shells',shell,'channel region pairs signed absolute relative'),
                        ('horizon',timeerr,'channel method months norm_mae norm_rmse nonpositive_panel')]:
        table=pd.DataFrame(val,columns=columns.split())
        table.to_csv(P/(name+'.csv'),index=False)
        print(name,table.round(6).to_string(index=False),sep='\n',flush=True)

def experiment():
    S=[1.5,3.,6.,9.]
    H=64.
    n=400
    R=4000
    C=2.7
    u0=np.indices((20,20)).reshape(2,-1).T
    loc=u0+.5+np.random.default_rng([26122026,2,41]).uniform(-.2,.2,(n,2))
    iid=np.random.default_rng([26122026,2,42]).standard_normal((n,R))
    u,v=[np.abs(np.subtract.outer(x,x)) for x in loc.T]
    d=np.maximum(u,v)
    I=np.eye(n)
    J=np.ones((n,n))
    P0=np.equal.outer(np.arange(n)//2,np.arange(n)//2).astype(float)
    D=np.exp(-(u+v)/4)
    D/=D.sum(1).max()
    assert d.max()<H/2 and d[P0>0].max()<S[0]
    def K(b):
        return (np.maximum(1-u/b,0)*np.maximum(1-v/b,0)-(b/H)**2)/n
    W={}
    rad=[]
    t=np.log(2*len(S)/.05)
    for s in S:
        A=K(s)/2-4*K(2*s)+4.5*K(3*s)
        T=A/(1-25*(s/H)**2)
        W[s,'three']=T
        W[s,'numerator']=A
        W[s,'one']=K(3*s)
        W[s,'cut']=(d<=s).astype(float)/n
        G,emax=base.graph(d<=s)
        assert emax<=1.e-8
        W[s,'graph']=G/n
        assert np.max(np.abs(T[d<=s]*n-1))<1e-9
        rad.append(2*C*(np.linalg.norm(T)*np.sqrt(t)+max(abs(eigvalsh(T)))*t))
    rad=np.maximum.accumulate(rad)
    sims=[];rows=[];results=[]
    for series,lamb,direction in [('finite',0,D),('mild',.5,D),('strong',1.5,D),('common',1.5,J/n)]:
        Sigma=.8*I+.2*P0+lamb*direction
        assert max(eigvalsh(Sigma))<=C+1.e-9
        truth=Sigma.sum()/n
        Y=np.linalg.cholesky(Sigma)@iid
        hat=[];bias=[];mu=[]
        out={'scenario':series,'draw':np.arange(R)}
        for (s,m),k in W.items():
            expectation=np.sum(k*Sigma)
            a=k@Sigma
            var=2*(a*a.T).sum()
            value=((k@Y)*Y).sum(0)
            out[m+'_'+str(s)]=value
            delta=expectation-truth
            z=(value.mean()-expectation)/np.sqrt(var/R)
            rows.append([series,lamb,s,m,truth,expectation,delta,np.sqrt(var+delta**2),value.mean(),
                         value.std(ddof=1)/np.sqrt(R),np.sqrt(np.mean((value-truth)**2)),
                         np.mean(value<=0),z])
            if m=='three':
                tau=np.abs(Sigma[d>s]).sum()/n
                bound=tau/(1-25*(s/H)**2)
                assert abs(delta)<=bound+1.e-9
                hat.append(value);bias.append(bound);mu.append(expectation)
        hat=np.stack(hat);bias=np.array(bias);mu=np.array(mu)
        ok=np.stack([(abs(hat[i:i+1]-hat[i+1:])<=4*rad[i+1:,None]).all(0) for i in range(len(S))])
        pick=ok.argmax(0)
        chosen=hat[pick,np.arange(R)]
        width=rad[pick]+bias[pick]
        diff=abs(chosen-truth)
        event=(abs(hat-mu[:,None])<=rad[:,None]).all(0)
        B=np.maximum.accumulate(bias[::-1])[::-1]
        assert np.all(diff[event]<=np.min(2*B+5*rad)+1.e-9)
        assert np.all(diff[event]<=width[event]+1.e-9)
        results.append([series,truth,np.mean(pick==0),np.mean(event),np.mean(diff<=width),np.mean(diff<=rad[pick]),
                        np.mean(2*width),np.sqrt(np.mean(diff**2)),np.mean(diff),bias[0],rad[0],np.min(np.sqrt(
                            np.mean((hat-truth)**2,axis=1)))])
        out.update(chosen=chosen,scale=np.array(S)[pick],half=width,simultaneous=event)
        sims.append(pd.DataFrame(out))
    exact=pd.DataFrame(rows,columns='scenario strength s method target mean bias rmse empirical sem ermse nonpositive z'.split())
    summary=pd.DataFrame(results,columns='scenario truth first simultaneous coverage uncorrected length rmse mae b1 r1 best_expost_three'.split())
    pd.concat(sims).to_csv(P/'gaussian_draws.csv.gz',index=False,compression={'method':'gzip','mtime':0},float_format='%.14g')
    exact.to_csv(P/'gaussian.csv',index=False)
    summary.to_csv(P/'gaussian_selection.csv',index=False)
    print(summary.round(5).to_string(index=False),flush=True)
    print('max absolute MC z',exact.z.abs().max(),flush=True)
    assert exact.z.abs().max()<5
    print('PASS Gaussian trace means and tail checks',flush=True)
if __name__=='__main__':
    real()
    experiment()
