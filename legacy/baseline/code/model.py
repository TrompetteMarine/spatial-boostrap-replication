"""Synthetic sensor panels. Latent inputs are returned separately from observables."""
import numpy as np
from scipy.special import ndtr
from scipy.interpolate import BSpline
from numpy.polynomial.legendre import leggauss

N = 96
TIMES = np.arange(-6, 6)
SIDES = (1, 2, 4, 8, 12, 16, 24)
CANDIDATES = (2, 3, 4, 6, 8, 12, 16, 24)
E, A = .36, .26
P, K, R, H = map(np.array, [[.45, .35, .20], [1., .92, 1.08],
                            [.90, .60, .15], [1.30, -.25, -3.4]])
F = np.arange(5, 16, 2)/10.
THRESH = np.array([-2., -1., 0., 1., 2.])
GRID = np.linspace(0, 1, 101)
PROBES = np.array([.2, .5, .8])
BASE = 25122026
BAD = .18

def pi0(s):
    return .4 + .18*np.cos(2*np.pi*s) - .07*np.sin(2*np.pi*s)

def tau0(s):
    return 1.30*np.sin(2*np.pi*s) - .30*np.cos(2*np.pi*s)

def basis(s):
    return BSpline.design_matrix(s, [0.]*4+[.25, .50, .75]+[1.]*4, 3).toarray()

def labels(x, y, side, dx, dy):
    return ((x-dx) % N // side)*(N//side) + (y-dy) % N // side

def generate(rep=0, side=8):
    """Simulate full population. Only select() passes columns to the estimator."""
    rng = np.random.default_rng([BASE, rep, 0])
    x,col = np.indices((N,N)).reshape(2,-1)
    n,m = x.size, (N//side)**2
    dx,dy = rng.integers(0, side, 2)
    c = labels(x,col,side,dx,dy)
    h = rng.choice(3,m,p=P)[c]
    v,z = rng.normal(size=(2,m))[:,c]
    q = rng.choice([-1,1],m)[c]
    s,u,ticket,draw = rng.random((4,n))
    g = (draw < E+A*q).astype(float)
    r = R[h]*(.7+.3*s)
    selected, random = ticket < r, ticket < .85*(P@R)
    always = u < .12
    complier = (~always) & (u < .12+K[h]*pi0(s))
    d = always+g*complier
    tau = tau0(s)+H[h]
    shock = rng.standard_normal((n,12))*.38
    for j in range(1,12):
        shock[:,j] = .35*shock[:,j-1] + np.sqrt(1-.35**2)*shock[:,j]
    signal = .70*v + .20*(h-1)
    intercept = signal + .50*rng.normal(size=n)+.90*(.5-u)+.40*(s-.5)
    change = .45*(.5-u)+.35*z
    y0 = intercept[:,None]+.025*TIMES+shock
    y0[:,6:] += change[:,None]
    y = y0.copy()
    y[:,6:] += (tau*d)[:,None]*F
    obs = dict(x=x, y=y, col=col,
               s=s, g=g, d=d)
    hidden = dict(c=c,h=h,offset=(int(dx),int(dy)),side=side,q=q,v=v,z=z,u=u,
                  signal=signal,complier=complier,tau=tau,r=r,y0=y0,
                  selected=selected,random=random)
    return obs,hidden

def select(obs, mask):
    return {k:v[mask] for k,v in obs.items()}

def target(sample=True, grid=GRID, order=100, with_cdf=True):
    """Superpopulation truth by integration over s, U|C and the three types."""
    a,w=leggauss(order)
    s,b=(a+1)*.5,w*.5
    k=P*(R if sample else np.ones(3))
    sw=b*(.7+.3*s if sample else 1.)
    joint = sw[:,None]*k
    wt=joint*pi0(s)[:,None]*K
    mass=wt.sum()
    tv=tau0(s)[:,None]+H
    fs=mass/joint.sum()
    scalar=(wt*tv).sum()/mass
    result=dict(retention=joint.sum(),fs=fs,rf=fs*scalar,mean=scalar,
                theta=tau0(grid)+(k*K)@H/(k@K),
                first=pi0(grid)*(k@K)/k.sum(),
                shares=wt.sum(axis=0)/mass,
                post=F*scalar, violation=scalar+BAD*A/(E*(1-E)*fs))
    if with_cdf:
        # Post-window mean of an AR(1) with stationary marginal sd .38.
        wv=.38**2*(6+2*sum((6-j)*.35**j for j in range(1,6)))/36
        sd=np.sqrt(.70**2+.50**2+.35**2+wv)
        yg=0.
        for h in range(3):
            u=.12+K[h]*pi0(s)[:,None]*s[None,:]
            mu=(.20*(h-1)+1.35*(.5-u)+.40*(s[:,None]-.5)+.025*2.5)
            t=(THRESH[:,None,None]-mu[None,:,:])
            yc=(ndtr((t-tv[None,:,h,None])/sd)-ndtr(t/sd))
            yg=yg+(wt[:,h]*(yc@b)).sum(axis=1)/mass
        result['cdf']=yg
    return result

def discover(x,y,pre):
    """Maximum correlation of pre-period squared differences with tile boundaries.
    Uses only coordinates of observed sites, pre means and known extent N.
    """
    a=np.full((N,N),np.nan)
    a[x,y]=pre
    scores=[]
    for ax in (0,1):
        gap=(a-np.roll(a,1,axis=ax))**2
        if ax: gap=gap.T
        n=np.isfinite(gap).sum(axis=1)
        z=np.nansum(gap,axis=1)
        out=[]
        for l in CANDIDATES:
            count=n.reshape(-1,l).sum(axis=0)
            total=z.reshape(-1,l).sum(axis=0)
            prob=count/n.sum()
            corr=(total-z.sum()*prob)/(n.sum()*np.nanstd(gap)*np.sqrt(prob*(1-prob)))
            out.append((np.max(corr),np.argmax(corr)))
        scores.append(out)
    j=int(np.argmax([a[0]+b[0] for a,b in zip(*scores)]))
    return (CANDIDATES[j],int(scores[0][j][1]),int(scores[1][j][1]),
            float((scores[0][j][0]+scores[1][j][0])/2))
