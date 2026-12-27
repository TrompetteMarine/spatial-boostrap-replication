"""Three fixed theory diagnostics. See ../freeze/designs.md. No outside data."""
import os
for t in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[t]='1'
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss
import pandas as pd
import sys, scipy, platform
from concurrent.futures import ProcessPoolExecutor
PTH=Path(__file__).resolve().parent
BASE=PTH.parent/'baseline'
sys.path.insert(0,str(BASE/'code'))
import model as m
from estimation import change
Z=1.959963985
def coords(N):
    return np.minimum(np.arange(N), N-np.arange(N))
def kern(N,b):
    v=np.maximum(1-coords(N)/b,0.)
    return np.outer(v,v)-b**2/N**2
def lag(N,R):
    h=(coords(N)<=R).astype(float)
    q=(2*R+1)**2/N**2
    return (np.outer(h,h)-q)/(1-q)
def triple(N,x,y,z):
    H=x*x+y*y+z*z+x*y+x*z+y*z
    w=np.array([z-y,x-z,y-x])*np.array([x*x,y*y,z*z])/((y-x)*(z-x)*(z-y)*(1-H/N**2))
    return sum(c*kern(N,b) for c,b in zip(w,[x,y,z]))
def quadratic(X,K):
    # All lags of a field. Subtracting the sample mean again changes no centered kernel.
    ac=np.fft.ifft2(abs(np.fft.fft2(X))**2).real/X.size
    return K.reshape(len(K),-1)@ac.ravel()
def projection(mq):
    a,w=leggauss(mq)
    s=np.concatenate([(a+1)/8+j/4 for j in range(4)])
    B=m.basis(s)
    wt=np.tile(w/8,4)*(.7+.3*s)*m.pi0(s)
    f=m.tau0(s)+(m.P*m.K*m.R)@m.H/(m.P@(m.K*m.R))
    return m.basis(m.PROBES)@np.linalg.solve(B.T@(wt[:,None]*B),B.T@(wt*f))
def archive(i):
    obs,h=m.generate(i)
    mask=h['selected'].reshape(m.N,m.N).astype(float)
    Ax=[]
    for ax in range(2):
        X=-(mask*np.roll(mask,1,axis=ax))
        a=(X if ax==0 else X.T).mean(axis=1)-X.mean()
        qs=[]
        for l in m.CANDIDATES:
            # E(XB)-E(X)E(B) divided by SD(B). SD(X) is identical for both axes
            # only in special cases, so restore the per-axis factor.
            q=a.reshape(-1,l).mean(axis=0)/np.sqrt(l-1)/X.std()
            qs.append((q.max(),q.argmax()))
        Ax.append(qs)
    k=np.argmax([u[0]+v[0] for u,v in zip(*Ax)])
    maskok=(m.CANDIDATES[k],Ax[0][k][1],Ax[1][k][1])==(8,*h['offset'])
    o=m.select(obs,h['selected'])
    Y=change(o)
    D=o['d']
    G=o['g']
    ar=G/G.sum()-(1-G)/(1-G).sum()
    tau=ar@Y/(ar@D)
    r=Y-tau*D
    r=r-np.where(G==1,r[G==1].mean(),r[G==0].mean())
    influence=np.zeros_like(mask)
    influence[h['selected'].reshape(m.N,m.N)]=m.N**2*ar*r/(ar@D)
    ests=quadratic(influence,np.stack([triple(m.N,8,12,16),lag(m.N,7)]))
    return [i,maskok,tau,*ests]
def doA(pool):
    pr=projection(80)
    np.testing.assert_allclose(pr,projection(120),rtol=0,atol=1.e-10)
    E=pd.read_csv(BASE/'output/estimates.csv').set_index('rep')
    B=pd.read_csv(BASE/'output/bootstrap.csv',dtype={'method':str})
    B=B[B.method=='learned'].set_index('rep')
    T=m.target()
    data=pd.DataFrame(pool.map(archive,range(1,1201),chunksize=12),columns=['rep','mask','point','three','cut']).set_index('rep')
    np.testing.assert_allclose(data.point,E.selected,atol=1e-10,rtol=0)
    data['level']=E.exact
    data['zero']=E.weakexact
    data['fitted']=B.mean_cover
    data['fitted_se']=B.mean_se
    for name in ['cut','three']:
        data[name+'_fail']=(data[name]<=0)
        data[name+'_cover']=(abs(data.point-T['mean'])*m.N<=Z*np.sqrt(data[name].clip(lower=0)))&(data[name]>0)
        data[name+'_minus_fitted']=data[name+'_cover']-data.fitted
    data['curve']=B.pointwise
    keep=[]
    for p,v in zip(['p20','p50','p80'],pr):
        data[p+'_projection']=(B[p+'_lo']<=v)&(B[p+'_hi']>=v)
        keep.append(p+'_projection')
    data['projection']=data[keep].mean(1)
    data.to_csv(PTH/'A_panels.csv')
    pd.DataFrame({'s':m.PROBES,'structural':T['theta'][[20,50,80]],'projection':pr}).to_csv(PTH/'A_truth.csv',index=False)
    print('A projection',pr)
    z=pd.DataFrame({'mean':data.mean(),'sem':data.sem()})
    z.to_csv(PTH/'A_summary.csv')
    print(z,flush=True)
def geography(N):
    i,j=np.indices((N,N))
    x,y=i%4,j%4
    k=(i//4+j//4)%4
    for t in range(3):
        x,y=np.where(k>t,3-y,x),np.where(k>t,x,y)
    zones=(i//4*(N//4)+j//4)*2+((x!=0)&(y!=0))
    tiles=((i-1)%N//2)*(N//2)+((j-1)%N//2)
    assert np.array_equal(np.bincount(zones.ravel()),np.tile([7,9],N*N//16))
    return zones,tiles
def irreg(args):
    N,st=args
    n=N*N
    zones,tiles=geography(N)
    ks=np.stack([lag(N,0)*(1-1/n),lag(N,3),triple(N,3,6,9),kern(N,9)])
    assert np.max(abs(ks.sum((1,2))))<1.e-9
    out=[]
    for i in range(st,st+40):
        g=np.random.default_rng([26122026,2,N,i])
        u,v=(g.normal(size=(2,N,N))+.5*g.normal(size=(2,n//8))[:,zones]+.4*g.normal(size=(2,n//4))[:,tiles])
        D=1/N+u
        Y=.5/N+.7*u+np.sqrt(.51)*v
        R=Y-.5*D
        ratio=Y.mean()/D.mean()
        est=quadratic(R,ks)
        if i==0:
            sums=np.array([sum(np.roll(np.roll(R,j,0),k,1) for j in range(b) for k in range(b)) for b in [3,6,9]])
            direct=(sums-sums.mean((1,2),keepdims=True))**2
            check=np.array([.5,-4,4.5])@(direct.mean((1,2))/np.array([9,36,81]))/(1-225/n)
            np.testing.assert_allclose(est[2],check,atol=1e-8,rtol=0)
        rz=np.bincount(zones.ravel(),weights=(R-R.mean()).ravel())
        Vg=(rz@rz)/n
        vd=quadratic(D,ks[2:3])[0]
        vw=quadratic(Y-ratio*D,ks[2:3])[0]
        out.append([N,i,N*R.mean(),N*D.mean(),*est,Vg,vd,vw])
    return out
def doB(pool):
    ns=[32,64,128]
    dat=pd.DataFrame([r for b in pool.map(irreg,[(N,st) for N in ns for st in range(0,1200,40)]) for r in b],
        columns=['N','rep','zR','zD','site','cut','three','b9','zone','vd','vw'])
    truth=.55*(1+.25*130/16+.16*4)
    names=['site','zone','cut','b9','three','vw']
    summary=[]
    for N,b in dat.groupby('N'):
        for name in names:
            v=b[name]
            accept=(v>0)&(b.zR.abs()<=Z*np.sqrt(v.clip(lower=0)))
            unbounded=(b.vd>0)&(b.zD**2<=Z**2*b.vd)
            summary.append([N,name,len(v),truth,v.mean(),v.sem(),np.sqrt(np.mean((v-truth)**2)),
                            (v<=0).mean(),accept.mean(),accept.sem(),unbounded.mean(),unbounded.sem(),(b.vd<=0).mean()])
    dat.to_csv(PTH/'B_panels.csv',index=False)
    s=pd.DataFrame(summary,columns='N method reps truth mean sem rmse fail cover mcse unbounded unbounded_se nonpositive_D'.split())
    s.to_csv(PTH/'B_summary.csv',index=False)
    print(s.round(4).to_string(index=False),flush=True)
def weak(args):
    N,st=args
    n=N*N
    i,j=np.indices((N,N))
    widths=np.array([1.,2.,3.,4.,6.,8.,12.])
    A=(1-widths**2/n)/(1-1/n)
    ke=np.stack([kern(N,b) for b in widths])
    U=[]
    for l in [3,6]:
        f=np.minimum(l,widths)
        H=f-(f*f-1)/(3*np.maximum(l,widths))
        J=H**2-1-widths**2*(l*l-1)/n
        d=J-A*J[0]
        U.append(d/np.linalg.norm(d))
    edge=np.array([[(X%l==0).astype(float) for X in (i,j)] for l in [3,6]])
    edge=(edge-edge.mean((2,3),keepdims=True))/edge.std((2,3),keepdims=True)
    t=1.6/np.sqrt(N)
    rows=[]
    for p in range(st,st+40):
        g=np.random.default_rng([26122026,3,N,p])
        noise=g.normal(size=(N,N))
        h,k=[g.normal(size=(N//l,N//l))[i//l,j//l] for l in [3,6]]
        for label,a,d in [('fixed',.6,0),('local',t,0),('mixed',t,t),('null',0,0)]:
            x=noise+a*h+d*k
            gaps=np.stack([(x-np.roll(x,1,axis=ax))**2 for ax in (0,1)])
            score=(edge*gaps).mean((2,3))/gaps.std((1,2))
            tfit=[3,6][score.sum(1).argmax()]
            V=quadratic(x,ke)
            proj=U@(V/V[0]-A)
            ray=[3,6][proj.argmax()] if proj.max()>0 else 0
            rows.append([N,p,label,tfit==3,ray==3,ray==0])
    return rows
def doC(pool):
    df=pd.DataFrame([r for b in pool.map(weak,[(N,s) for N in [24,48,96] for s in range(0,1000,40)]) for r in b],
                    columns='N rep regime edge ray none'.split())
    df.to_csv(PTH/'C_panels.csv',index=False)
    s=df.groupby(['N','regime'])[['edge','ray','none']].agg(['mean','sem'])
    s.to_csv(PTH/'C_summary.csv')
    print(s.round(4),flush=True)
if __name__=='__main__':
    print(platform.python_version(),np.__version__,pd.__version__,scipy.__version__,flush=True)
    with ProcessPoolExecutor(4) as pool:
        for name in sys.argv[1:] or 'ABC':
            {'A':doA,'B':doB,'C':doC}[name](pool)
