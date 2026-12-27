"""Independent deterministic readback: exact kernel costs, graph obstructions, and panel checks."""
from fractions import Fraction as F
import itertools as it
import sympy as sp
import pandas as pd
import numpy as np
from pathlib import Path
import sys
root=Path(__file__).parent.resolve()
sys.path.insert(0,str(root.parent/'baseline'/'code'))
import model
def cost(N,R,B):
    x,y,z=B
    n=N**2
    m=(2*R+1)**2
    h=x*x+y*y+z*z+x*y+x*z+y*z
    w=[F(b*b*n, (b-p)*(b-q)*(n-h)) for b,p,q in [(x,y,z),(y,x,z),(z,x,y)]]
    e=F()
    a=F()
    for i,j in it.product(range(N), repeat=2):
        u,v=min(i,N-i),min(j,N-j)
        d=sum(t*(F(max(b-u,0)*max(b-v,0),b*b)-F(b*b,n)) for t,b in zip(w,B))
        if max(u,v)<=R: assert d==1
        e+=d*d
        a+=d
    assert a==0
    loss=e/n/F(m,n-m)
    print(f'N={N} R={R} sizes={B} exact relative variance {loss}, {float(loss):.6f}')
def graph():
    total=good=0
    for n in range(1,6):
        E=list(it.combinations(range(n),2))
        for mask in range(2**len(E)):
            edges=[e for j,e in enumerate(E) if (mask>>j)&1]
            B=sp.zeros(n,len(edges))
            nbr=[[] for i in range(n)]
            for j,(u,v) in enumerate(edges):
                B[u,j]=B[v,j]=1
                nbr[u].append(v)
                nbr[v].append(u)
            ok=True
            seen={}
            for i in range(n):
                if i in seen:continue
                q=[i]
                seen[i]=1
                bip=True
                for u in q:
                    for v in nbr[u]:
                        if v not in seen:
                            seen[v]=-seen[u]
                            q.append(v)
                        elif seen[u]==seen[v]:bip=False
                if bip and sum(seen[u] for u in q)!=0:ok=False
            assert ok==(B.rank()==B.row_join(sp.ones(n,1)).rank())
            total+=1
            good+=ok
    print('forbidden graphs',total,'feasible',good)
def panel():
    a=pd.read_csv(root/'A_panels.csv')
    b=pd.read_csv(root/'B_panels.csv')
    c=pd.read_csv(root/'C_panels.csv',keep_default_na=False)
    assert set(c.regime)=={'fixed','mixed','null','local'} and (c!='').all().all()
    assert len(a)==1200 and len(b)==3600 and len(c)==12000
    assert not any(d.isna().any().any() for d in [a,b,c])
    assert len(c[['N','rep']].drop_duplicates())==3000
    for name in ['mask','three_fail','three_cover','cut_cover','fitted','zero','level']:
        print(name, int(a[name].sum()),'of',len(a))
    N=32
    y=b.query('N==32 and rep==0').iloc[0]
    rng=np.random.default_rng([26122026,2,32,0])
    x=rng.normal(size=(2,N,N))
    z=rng.normal(size=(2,128))
    t=rng.normal(size=(2,256))
    for i,j in it.product(range(N), repeat=2):
        p,q=i//4,j//4
        r,s=i%4,j%4
        for _ in range((p+q)%4): r,s=3-s,r
        x[:,i,j]+=.5*z[:,2*(p*8+q)+int(r*s>0)]+.4*t[:,((i-1)%N//2)*16+((j-1)%N//2)]
    e=.2*x[0]+np.sqrt(.51)*x[1]
    err=e-e.mean()
    q=sum((err*np.roll(err,(i,j),axis=(0,1))).mean() for i,j in it.product(range(-3,4),repeat=2))/(1-49/1024)
    V=[]
    for side in [3,6,9]:
        X=np.tile(err,(2,2))
        V.append(np.mean([X[i:i+side,j:j+side].sum()**2/side**2 for i,j in it.product(range(N),repeat=2)]))
    np.testing.assert_allclose([y.cut,y.three,y.zR],[q,(V[0]-8*V[1]+9*V[2])/2/(1-225/1024),N*e.mean()],atol=1.e-8,rtol=0)
    assert abs(.55*(1+.25*(7**2+9**2)/16+.16*(4**2/4))-2.0191875)<1e-10
    for N,bn in b.groupby('N'):
        assert len(bn)==1200
        for which in ['three','site','zone','b9','cut','vw']:
            ok=float(((bn[which]>0)&(bn.zR**2<=1.959963985**2*bn[which])).mean())
            s=pd.read_csv(root/'B_summary.csv').query('N==@N and method==@which').iloc[0]
            assert abs(ok-s.cover)<1e-12
            assert abs(s.fail-(bn[which]<=0).mean())<1.e-12
        assert not np.any(bn.zD**2==1.959963985**2*bn.vd)
        print(N,'three nonpositive',int((bn.three<=0).sum()),'unbounded',int((bn.zD**2<1.959963985**2*bn.vd).sum()))
    obs,h=model.generate(1)
    Q=h['selected'].reshape(96,96)
    sel=[]
    for l in model.CANDIDATES:
        best=[]
        for axis in (0,1):
            values=-(Q&np.roll(Q,1,axis=axis)).astype(float)
            ix=np.indices(Q.shape)[axis]
            cc=[np.corrcoef(values.ravel(),(ix%l==d).ravel())[0,1] for d in range(l)]
            best.append((max(cc),int(np.argmax(cc))))
        sel.append((best[0][0]+best[1][0],l,best[0][1],best[1][1]))
    assert (max(sel)[1:]==(8,*h['offset']))==bool(a['mask'].iat[0])
    print('panel, flag, kernel and selection checks passed')
if __name__=='__main__':
    cost(96,7,[8,12,16])
    for n in [32,64,128]:cost(n,3,[3,6,9])
    graph()
    panel()
