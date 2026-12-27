"""Recreate compact tables from replication-level estimates without re-simulating."""
from pathlib import Path
import numpy as np
import pandas as pd
from model import target, THRESH, GRID, SIDES, TIMES
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'output'

def summarize(out=OUT):
    a=pd.read_csv(out/'estimates.csv')
    b=pd.read_csv(out/'bootstrap.csv',dtype={'method':str})
    d=pd.read_csv(out/'deletions.csv')
    s=pd.read_csv(out/'stress.csv')
    c=np.load(out/'curves.npz')
    tr=target()
    src=target(False)
    n=len(a)
    rows=[]
    for col in ['census','ignorable','selected','marginal','tile','calibrated','oracle','blackout',
                'violation','fs','rf','placebo']:
        x=a[col]
        v=tr[col] if col in ['fs','rf'] else (0 if col=='placebo' else
           tr['mean'] if col in ['selected','violation'] else src['mean'])
        rows.append(dict(method=col,target=v,mean=x.mean(),mcse=x.sem(),sd=x.std(),
            bias=x.mean()-v,rmse=np.sqrt(((x-v)**2).mean()),pos=(x>0).mean(),
            p025=x.quantile(.025),p975=x.quantile(.975)))
    pd.DataFrame(rows).to_csv(out/'summary_mean.csv',index=False)
    rows=[]
    for key in [str(j) for j in SIDES]+['learned','oracle']:
        x=b[b.method==key]
        z=x.drop(columns=['method','rep']).mean().to_dict()
        z.update(method=key,mcse_coverage=x.mean_cover.sem(),mcse_pointwise=x.pointwise.sem(),
                 mcse_width=x.mean_width.sem())
        rows.append(z)
    pd.DataFrame(rows).to_csv(out/'summary_boot.csv',index=False)
    de=d.groupby('side').mean().drop(columns='rep')
    for k in ['effect','fs','rf']:
        for name in ['spatial','random']:
            de[name+'_'+k+'_rms']=np.sqrt(de[name+'_'+k+'_ms'])
        de[k+'_ratio']=de['spatial_'+k+'_rms']/de['random_'+k+'_rms']
    de.to_csv(out/'summary_delete.csv')
    se=s.groupby(['side','strength']).agg(
        exact=('exact','mean'),side_only=('side_only','mean'),corr=('corr','mean'),
        empty=('empty','mean'),calibrated=('calibrated','mean'),sd=('calibrated','std'),
        original=('selected','mean'),mcse_exact=('exact','sem'))
    se.to_csv(out/'summary_recovery.csv')
    curves=[]; losses=[]
    for suf,key,obj in [('', 'selected',tr),('_cal','calibrated',src)]:
        for j,g in [('theta',GRID),('first',GRID),('form',GRID),('cdf',THRESH),('post',TIMES[6:]),('linear',GRID)]:
            true=obj['theta'] if j=='linear' else (obj['first']*obj['theta'] if j=='form' else obj[j])
            v=c[j+suf]
            lo,hi=np.quantile(v,[.05,.95],axis=0)
            for i,xi in enumerate(g):
                curves.append(dict(method=key,variable=j,grid=xi,truth=true[i],
                    mean=v[:,i].mean(),mcse=v[:,i].std(ddof=1)/np.sqrt(n),q05=lo[i],q95=hi[i],
                    rmse=np.sqrt(np.mean((v[:,i]-true[i])**2))))
        for model in ['mean','linear','theta','first','form']:
            loss=a[key+'_ise_'+model]
            losses.append(dict(method=key,model=model,rmise=np.sqrt(loss.mean()),
              mcse_delta=loss.sem()/(2*np.sqrt(loss.mean())),median_root=np.median(np.sqrt(loss)),
              q95_root=np.quantile(np.sqrt(loss),.95),qmax_root=np.sqrt(loss.max())))
    pd.DataFrame(curves).to_csv(out/'summary_curves.csv',index=False)
    pd.DataFrame(losses).to_csv(out/'summary_losses.csv',index=False)
    a[['nA','nB','lhat','exact','weakexact','empty','corr','weakcorr','adj_cover',
       'adj_width','blackout_exact','mineig']].agg(['mean','sem','std','min','max']).T.to_csv(out/'summary_other.csv')
    print('Summarized %d panels.' % n)
if __name__=='__main__': summarize()
