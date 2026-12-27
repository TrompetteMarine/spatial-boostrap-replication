"""Exact checks for the fixed-dimensional extension. No random samples."""
from itertools import combinations, product
from fractions import Fraction as R
import sympy as sp

def norm2(a):
    return sum(z*z for z in a)

def risk():
    n=5
    edges=[ij for ij in combinations(range(n),2) if ij!=(0,1)]
    B=sp.zeros(n,len(edges))
    for k,(i,j) in enumerate(edges):
        B[i,k]=B[j,k]=1
    v=B.T*(B*B.T).inv()*sp.ones(n,1)
    assert B*v==sp.ones(n,1)
    K=sp.ones(n)/n
    for z,(i,j) in zip(v,edges):
        K[i,j]=K[j,i]=K[i,j]-z
    assert K*sp.ones(n,1)==sp.zeros(n,1)
    assert norm2(K)==2*norm2(v)-1
    assert all(K[i,j]==R(1,n) for i in range(n) for j in range(n)
               if i==j or set((i,j))=={0,1})
    for p in (1,2,3):
        value=0
        for a,b in product(range(p),repeat=2):
            K0=sp.zeros(n*p)
            for i,j in product(range(n),repeat=2):
                K0[p*i+a,p*j+b]=K[i,j]
            # Symmetrize each bilinear form separately, including both off-diagonals.
            K0=(K0+K0.T)/2
            value+=2*norm2(K0)
        assert value==p*(p+1)*norm2(K)
        print('K5 minus 01  p',p,'squared norm',norm2(K),'Gaussian risk',value)

def diameter():
    u=sp.ones(3,1)
    x=sp.Matrix([1,-1,1])/4
    D=u*x.T+x*u.T
    assert D[0,1]==D[1,2]==0
    assert D.trace()!=0
    P=sp.eye(3)-u*u.T/3
    for p in (1,2,3):
        stack=lambda A:sp.kronecker_product(A,sp.eye(p))
        left=stack((sp.eye(3)-D)/2)
        right=stack((sp.eye(3)+D)/2)
        for A in (left,right):
            assert all(0<=l<=1 for l in A.eigenvals())
        assert stack(P)*(right-left)*stack(P)==sp.zeros(3*p)
        gap=stack(u.T)*(right-left)*stack(u)/3
        assert gap==sp.eye(p)/2 and norm2(gap)==R(p,4)
        print('path 3  p',p,'op diameter 1/2 squared Frobenius',norm2(gap))

def rectangles():
    H=20
    # In a padded Euclidean region, including two points exactly at range.
    pts=[(R(i,4),R(j,4)) for i,j in [(22,22),(25,23),(30,24),(49,47),(52,54)]]
    widths=(2,3,4)
    n=len(pts)
    def gram(b):
        def parts(axis):
            stops=sorted({R(0),R(H)} | {(s[axis]-k)%H for s in pts for k in (0,b)})
            return [((x+y)/2,y-x) for x,y in zip(stops,stops[1:])]
        S=[[R(0)]*n for _ in pts]
        for (x,a),(y,c) in product(parts(0),parts(1)):
            I=[int(((i-x)%H<b) and ((j-y)%H<b))-R(b*b,H*H) for i,j in pts]
            for i,j in product(range(n),repeat=2):
                S[i][j]+=a*c*I[i]*I[j]/(b*b)
        return S
    G=[gram(b) for b in widths]
    for k,b in enumerate(widths):
        for i,j in product(range(n),repeat=2):
            a,c=[abs(h-l) for h,l in zip(pts[i],pts[j])]
            assert G[k][i][j]==max(1-a/b,0)*max(1-c/b,0)-R(b*b,H*H)
    h=sum(b*b for b in widths)+sum(v*w for v,w in combinations(widths,2))
    hits=0
    for i,j in product(range(n),repeat=2):
        if max(abs(x-y) for x,y in zip(pts[i],pts[j]))<=2:
            val=sum(R(b*b,t)*G[k][i][j] for k,(b,t) in enumerate(zip(widths,(2,-1,2))))
            assert val/(1-R(h,H*H))==1 and val/(1-R(h,n))!=1
            hits+=1
    print('continuous origins',n*n*len(G),'pair integrals verified. Calibrated',hits,
          'permitted ordered pairs. Wrong area failed on all',hits)
if __name__=='__main__':
    risk()
    diameter()
    rectangles()
    print('PASS')

