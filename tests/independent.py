"""Audit the archived source files with no original implementation imports.

Run from this directory. Requires numpy, scipy, and Python 3.10+.
"""
import csv
import hashlib
import json
import math
import re
import statistics
import tarfile
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
import numpy as np
from scipy.spatial.distance import pdist

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data'
OUT=ROOT/'results'
widths=(50,100,200,400,800,1600)
H=12000
tol=2e-8
results={}
errors=defaultdict(list)
coverage={}
def close(a,b,group):
    diff=abs(a-b)
    assert math.isclose(a,b,rel_tol=tol,abs_tol=tol),(group,a,b,diff)
    errors[group].append(diff/max(1,abs(b)))
def checkcsv(file,keys,expected):
    with open(OUT/(file+'.csv'),encoding='utf-8-sig') as f:
        rows=list(csv.DictReader(f))
    seen=set()
    for row in rows:
        key=tuple(row[k] for k in keys)
        assert key in expected and key not in seen,(file,key)
        seen.add(key)
        for k,a in expected[key].items():
            b=row[k]
            if isinstance(a,(bool,np.bool_,str,int)):
                assert str(a)==b,(file,key,k,str(a),b)
            else:
                close(float(a),float(b),file)
    assert len(seen)==len(expected),(file,len(seen),len(expected))
    results[file+'_checked_rows']=len(seen)

def projected(p):
    # 3D tangent basis with chord-preserving radial distance.
    def xyz(lat,lon):
        phi,lam=map(math.radians,[lat,lon])
        return np.array([math.cos(phi)*math.cos(lam),math.cos(phi)*math.sin(lam),math.sin(phi)])
    z=xyz(39,-96)
    E=np.cross([0,0,1.],z)
    E/=np.linalg.norm(E)
    N=np.cross(z,E)
    def f(lat,lon):
        a=xyz(float(lat),float(lon))
        d=a-z
        plane=np.array([E@d,N@d])
        return 6371*np.linalg.norm(d)*plane/np.linalg.norm(plane)
    return np.array([f(*r) for r in p])

def bls():
    with open(DATA/'CenPop2020_Mean_ST.txt',encoding='utf-8-sig') as f:
        states={row['STATEFP']:row for row in csv.DictReader(f)
           if row['STNAME'] not in {'Alaska','District of Columbia','Hawaii','Puerto Rico'}}
    assert len(states)==48
    codes=sorted(states,key=lambda k:states[k]['STNAME'])
    loc=projected([(states[i]['LATITUDE'],states[i]['LONGITUDE']) for i in codes])
    months={i:{} for i in codes}
    IDs={}
    notes=set()
    with open(DATA/'la.data.3.AllStatesS') as f:
        for line in f:
            rec=line.strip().split()
            match=re.fullmatch(r'LASST([0-9]{2})0{12}3',rec[0])
            if not match or match[1] not in states: continue
            sid=match[1]
            IDs[sid]=rec[0]
            m=int(rec[2][1:])
            if not 1<=m<=12: continue
            key=12*int(rec[1])+m-1
            if key<12*1977-1 or key>=12*2025: continue
            assert key not in months[sid]
            value=Decimal(rec[3])*10
            assert value==int(value)
            months[sid][key]=int(value)
            notes.update(rec[4:])
    assert {len(d) for d in months.values()}=={577}
    checkcsv('states',['STATEFP'],{(str(int(k)),):dict(STNAME=states[k]['STNAME'],series=IDs[k],
        POPULATION=int(states[k]['POPULATION']),LATITUDE=float(states[k]['LATITUDE']),
        LONGITUDE=float(states[k]['LONGITUDE']),x=x,y=y) for k,(x,y) in zip(codes,loc)})
    vals={}
    monthly=[]
    for year in range(1977,2025):
        d=np.array([[months[i][m]-months[i][m-1] for i in codes] for m in range(12*year,12*(year+1))])
        exact_num=int(sum(int(sum(v))**2 for v in d))
        vals[year]={'Unemployment':d/10}
        monthly.extend([(year,i+1,int(sum(v))) for i,v in enumerate(d)])
        if year in (1977,2005,2008,2009,2019,2020,2021,2024):
            results['BLS-W-'+str(year)]=dict(numerator=exact_num,denominator=57600,
                 W=exact_num/57600,monthly_tenths_sums=[int(sum(v)) for v in d])
    results['BLS-observations']=sum(map(len,months.values()))
    results['BLS-notes']=list(notes)
    with open('BLS-state-change-sums.csv','w') as f:
        w=csv.writer(f);w.writerow(['year','month','sum_first_difference_in_tenths']);w.writerows(monthly)
    return loc,vals

def noaa():
    keys={}
    with open(DATA/'ushcn-v2.5-stations.txt',encoding='latin-1') as f:
        for line in f:
            k,lat,lon,elev,state,*_=line.split()
            assert k not in keys
            keys[k]=(float(lat),float(lon),state)
    ids=sorted(keys)
    assert len(ids)==1218
    place={st:i for i,st in enumerate(ids)}
    arr=np.full((2,80,12,len(ids)),np.nan)
    records=re.compile(rb'(.{6})(.)(.)(.)')
    for ch,name in enumerate(['tavg','prcp']):
        used=set()
        with tarfile.open(DATA/(name+'.tar.gz')) as tf:
            for member in tf:
                if not member.isfile():continue
                k=Path(member.name).name.split('.')[0]
                assert k not in used
                used.add(k)
                dest=place[k]
                seen=set()
                for line in tf.extractfile(member):
                    assert line[:11].decode()==k
                    yr=int(line[12:16])
                    if not 1941<=yr<=2020:continue
                    assert yr not in seen
                    seen.add(yr)
                    obs=records.findall(line[16:])
                    assert len(obs)==12
                    for mon,(value,dm,qc,ds) in enumerate(obs):
                        v=int(value)
                        if dm==b'E' or qc.strip() or v==-9999 or (ch==1 and v<0):continue
                        arr[ch,yr-1941,mon,dest]=v
        assert used==set(keys)
    keep=np.isfinite(arr.reshape(2,40,2,12,-1)).all((0,2))
    dev=keep[:20].sum((0,1)); ev=keep[20:].sum((0,1))
    use=dev>=216
    assert use.sum()==1092
    sites=[k for k in ids if use[place[k]]]
    loc=projected([keys[k][:2] for k in sites])
    checkcsv('network',['station'],{(k,):dict(state=keys[k][2],lat=keys[k][0],lon=keys[k][1],
          development=dev[place[k]]/240,evaluation=ev[place[k]]/240,primary=True,
          sensitivity=bool(ev[place[k]]>=216),x=x,y=y) for k,(x,y) in zip(sites,loc)})
    vals={}
    for t in range(40):
        A=arr[:,2*t:2*t+2,:,:][:,:,:,use]
        X=(A[0,1]-A[0,0])/math.sqrt(20000)
        Y=(np.sqrt(A[1,1])-np.sqrt(A[1,0]))/math.sqrt(20)
        X[~keep[t][:,use]]=0
        Y[~keep[t][:,use]]=0
        vals[1942+2*t]={'Temperature':X,'Precipitation':Y}
    results['NOAA-stations']=len(sites)
    results['NOAA-common-complete-pairs']=int(keep[:,:,use].sum())
    return loc,vals

def key(*xs):return tuple(map(str,xs))
def ratio(s):return (H**2-25*s*s)/(H**2)
momentcsv={}; matrixcsv={}
def moments(loc,vals):
    n=len(loc)
    ii,jj=np.triu_indices(n,1)
    dc=np.column_stack([pdist(loc[:,[a]]) for a in range(2)])
    assert np.max(dc)<H/2
    hi=dc.max(axis=1)
    lo=dc.min(axis=1)
    def flat(s):
        a,b=hi/s,lo/s
        g=np.select([a<=1,a<=2,a<=3],[1.,1.+(a-1)*(1-b)/2,(3-a)*(3-b)/2],0.)
        return 1+(g-1)/ratio(s)
    diagL=0.
    Lw=np.zeros(len(ii))
    for b in [300,1200,4800]:
        diagL+=1-(b/H)**2
        Lw+=(np.maximum(0,b-hi)*np.maximum(0,b-lo))/(b*b)-(b/H)**2
    tri=np.stack([flat(s) for s in widths])
    tail=np.stack([hi>s for s in widths]).astype(float)
    expected={}
    for year,D in vals.items():
        expected[year]={}
        tmp={}
        for name,A in D.items():
            n=len(A.T)
            d=n*12
            W=math.fsum(float(np.sum(t))**2 for t in A)/d
            C=(A.T@A)/d
            pairs=2*C[ii,jj]
            diag=np.trace(C)
            close(W,diag+pairs.sum(),'covariance_identity')
            T=diag+tri@pairs
            tau=tail@np.abs(pairs)
            L=max(1e-10,diagL*diag+Lw@pairs)
            expected[year][name]=(W,T,tau,L)
            tmp[name]=C[ii,jj]**2
            for z,s in enumerate(widths):
                assert abs(W-T[z])<=tau[z]/ratio(s)+tol
                momentcsv[key(year,name,s)]=dict(n=n,W=W,T=T[z],tau=tau[z],scale=L,bias=W-T[z])
        if 'Precipitation' in D:
            x,y=D['Temperature'],D['Precipitation']
            ab=(x.T@y)/d
            cross=sum(np.sum(x[j])*np.sum(y[j]) for j in range(12))/d
            est=ab.trace()+tri[-1]@(ab[ii,jj]+ab[jj,ii])
            bound=2*tail[-1]@np.sqrt(sum(tmp.values())+ab[ii,jj]**2+ab[jj,ii]**2)/ratio(1600)
            a,b=expected[year].values()
            err=math.hypot(a[0]-a[1][-1],b[0]-b[1][-1],math.sqrt(2)*(cross-est))
            ref=math.hypot(a[0],b[0],math.sqrt(2)*cross)
            matrixcsv[key(year)]=dict(cross=cross,estimated=est,bound=bound,fro_error=err,fro_reference=ref)
    return expected

if __name__=='__main__':
    cases={}
    for name,get in [('BLS',bls),('NOAA',noaa)]:
        print('Extracting',name,flush=True)
        a,b=get()
        print('Rebuilding moments',name,flush=True)
        cases[name]=moments(a,b)
    checkcsv('moments',['end','name','s'],momentcsv)
    checkcsv('matrix',['end'],matrixcsv)
    print(results,flush=True)
def sd(vals):return max(statistics.pstdev(map(float,vals)),1e-10)
def avg(vals):return statistics.mean(map(float,vals))
def avg_pos(vals):return max(1e-10,avg(vals))
rankcsv={}
intervalcsv={}
countcsv={}
historicalcsv={}
def analyze(panel,D,normalize):
    ys=sorted(D)
    chans=list(D[ys[0]])
    train=ys[:-20]
    pool=ys[-20:]
    if panel=='BLS':
        assert train==list(range(1977,2005)) and pool==list(range(2005,2025))
    else:
        assert train==list(range(1942,1982,2)) and pool==list(range(1982,2022,2))
    if normalize:
        results[panel+'-calendar']=dict(train=train,pool=pool,chronological_cal=pool[:10],chronological_test=pool[10:])
    def raw(y,j):return D[y][j][0]
    def scale(y,j):return D[y][j][3] if normalize else 1.
    def rhs(y,j,l):return D[y][j][1][l]
    def tail(y,j,l):return D[y][j][2][l]
    axes=range(len(widths))
    def discrepancy(y,j,l):return (raw(y,j)-rhs(y,j,l))/scale(y,j)
    # Fit using the explicit training list, before touching holdout features.
    mu={(j,l):avg(discrepancy(y,j,l) for y in train) for j in chans for l in axes}
    sigma={(j,l):sd(discrepancy(y,j,l) for y in train) for j in chans for l in axes}
    tscale={(j,l):avg_pos(tail(y,j,l)/scale(y,j) for y in train) for j in chans for l in axes}
    refmu={j:avg(raw(y,j)/scale(y,j) for y in train) for j in chans}
    refsd={j:sd(raw(y,j)/scale(y,j) for y in train) for j in chans}
    def zscore(y,j,l):return abs(discrepancy(y,j,l)-mu[j,l])/sigma[j,l]
    def tail_score(y,j,l):return tail(y,j,l)/scale(y,j)/tscale[j,l]
    def score(y):return max(max(zscore(y,j,l),tail_score(y,j,l)) for j in chans for l in axes)
    def direct(y):return max(abs(raw(y,j)/scale(y,j)-refmu[j])/refsd[j] for j in chans)
    for scheme in ['masked','later']:
        test=pool if scheme=='masked' else pool[10:]
        ctr=dict(tail=0,signed=0,joint=0,direct=0)
        failed={k:[] for k in ctr}
        for target in test:
            cal=set(pool)-{target} if scheme=='masked' else set(pool[:10])
            assert target not in cal and not cal.intersection(train)
            if scheme=='later':assert max(cal)<target
            # 95 percent of 20 is 19, 90 percent of 11 rounds up to 10.
            k=19 if scheme=='masked' else 10
            assert k==len(cal)
            q=max(score(y) for y in cal); qw=max(direct(y) for y in cal)
            # Strict rank criterion includes every index including the target.
            strict_count=sum(score(y)<score(target) for y in cal|{target})
            assert (strict_count>=k)==(score(target)>q)
            tailok={j:max(tail_score(target,j,l) for l in axes)<=q for j in chans}
            signedok={j:max(zscore(target,j,l) for l in axes)<=q for j in chans}
            passes=dict(tail=all(tailok.values()),signed=all(signedok.values()),
                        joint=strict_count<k,direct=direct(target)<=qw)
            assert passes['joint']==(passes['signed'] and passes['tail'])
            for k,ok in passes.items():
                ctr[k]+=int(ok)
                if not ok:failed[k].append(target)
            rankcsv[key(panel,normalize,scheme,target)]=dict(
                score=score(target),cutoff=q,direct_q=qw,**passes)
            # Build interval from calibration and only contemporaneously
            # available compressed ordinates, never target W or tau.
            for j in chans:
                ll=scale(target,j)
                slo=[];shi=[];alo=[];ahi=[]
                for l in axes:
                    x=rhs(target,j,l)
                    center=x+mu[j,l]*ll
                    sr=q*sigma[j,l]*ll
                    ar=min(tscale[j,m] for m in range(l+1))*q*ll/ratio(widths[l])
                    slo.append(center-sr);shi.append(center+sr)
                    alo.append(x-ar);ahi.append(x+ar)
                endpoints={
                    'signed':(max(slo),min(shi)),
                    'absolute':(max(alo),min(ahi)),
                    'joint':(max(slo+alo),min(shi+ahi)),
                    'direct':((refmu[j]-qw*refsd[j])*ll,(refmu[j]+qw*refsd[j])*ll)}
                w=raw(target,j)
                for method,(left,right) in endpoints.items():
                    left=max(left,0)
                    passed=left<=w<=right
                    forced=max(abs(w-left) if w<left else 0.,abs(w-right) if w>right else 0.)
                    intervalcsv[key(j,normalize,scheme,target,method)]=dict(W=w,
                       lo=left,hi=right,width=max(0.,right-left),empty=left>right,hit=passed,gap=forced,
                       tail=tailok[j],signed=signedok[j],raw_error=abs(w-rhs(target,j,-1)),
                       corrected_error=abs(w-rhs(target,j,-1)-ll*mu[j,len(widths)-1]))
        countcsv[key(panel,normalize,scheme)]=dict(N=len(test),**ctr)
        coverage[str((panel,normalize,scheme))]=dict(counts=ctr,misses=failed)
        if scheme=='masked':assert ctr['joint']>=19 and ctr['direct']>=19
        for j in chans:
            for method in ['signed','absolute','joint','direct']:
                vectors=[intervalcsv[key(j,normalize,scheme,y,method)] for y in test]
                summary={k:[a[k] for a in vectors] for k in vectors[0]}
                total_width=math.fsum(summary['width'])
                total_W=math.fsum(summary['W'])
                historicalcsv[key(j,normalize,scheme,method)]=dict(N=len(test),
                    hit=int(sum(summary['hit'])),empty=int(sum(summary['empty'])),
                    mean_W=total_W/len(test),mean_width=total_width/len(test),
                    raw=avg(summary['raw_error']),corrected=avg(summary['corrected_error']),
                    maxgap=max(summary['gap']),width_ratio=total_width/total_W)
                if panel=='BLS' and scheme=='later':
                    W=summary['W']
                    Width=summary['width']
                    yr=test.index(2020)
                    results['BLS-chronology-'+str(normalize)+'-'+method]={
                       'W_2020_share':W[yr]/total_W,'width_2020_share':Width[yr]/total_width,
                       'sum_ratio':total_width/total_W,
                       'other_ratio':(total_width-Width[yr])/(total_W-W[yr]),
                       'per_year_mean_ratio':avg(b/a for a,b in zip(W,Width)),
                       'per_year_median_ratio':statistics.median([b/a for a,b in zip(W,Width)])}
if __name__=='__main__':
    for name,panel in cases.items():
        for norm in [False,True]:analyze(name,panel,norm)
    checkcsv('rank',['panel','normalized','scheme','end'],rankcsv)
    checkcsv('intervals',['name','normalized','scheme','end','method'],intervalcsv)
    checkcsv('counts',['panel','normalized','scheme'],countcsv)
    checkcsv('historical',['name','normalized','scheme','method'],historicalcsv)
    results['residuals']={k:dict(n=len(v),max_abs_delta_over_max_1_reference=max(v)) for k,v in errors.items()}
    results['first_stage_counts']=coverage
    scalar=lambda x: x.item() if hasattr(x,'item') else str(x)
    print(json.dumps(results,indent=2,default=scalar))
    with open('audit.json','w') as f:
        json.dump(results,f,indent=2,default=scalar)
    with open('reconstructed_intervals.csv','w') as f:
        w=csv.writer(f)
        w.writerow(['series','scaled','scheme','end','method',*next(iter(intervalcsv.values()))])
        for k,r in intervalcsv.items():w.writerow([*k,*r.values()])
    print('PASS all raw-to-published checks')
