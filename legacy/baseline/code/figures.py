"""Draw print figures directly from saved panel data and simulation summaries."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap,ListedColormap,BoundaryNorm
from matplotlib.ticker import PercentFormatter
import numpy as np
import pandas as pd
from model import discover,N,labels,target,H
from scale import SCALES, CAND, BASE, LINK
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'output'
FIG=ROOT/'figures'
FIG.mkdir(exist_ok=True)
plt.rcParams.update({'font.size':9.2,'axes.titlesize':9.9,'axes.titleweight':'semibold',
                    'axes.labelsize':9,'xtick.labelsize':8.3,'ytick.labelsize':8.3,
                    'legend.fontsize':8.15,'font.family':'DejaVu Sans','axes.spines.right':False,
                    'axes.spines.top':False,'axes.edgecolor':'#91a0a9','axes.linewidth':.65,
                    'axes.labelcolor':'#192e3c','text.color':'#142a3a','axes.titlecolor':'#102938',
                    'xtick.color':'#324856','ytick.color':'#324856','xtick.major.size':2.8,
                    'ytick.major.size':2.8,'pdf.fonttype':42,'ps.fonttype':42,
                    'savefig.dpi':320,'axes.unicode_minus':True,'lines.linewidth':1.65,
                    'axes.titlelocation':'left','axes.titlepad':7})
ink='#112d41'; teal='#08776f'; rust='#b14b20'; steel='#657784'; shade='#c4e3df'
def blank(titles,height=2.65):
    f,axs=plt.subplots(1,len(titles),figsize=(6.55,height))
    f.subplots_adjust(left=.085,right=.983,top=.855,bottom=.215,wspace=.31)
    for ax,t in zip(axs,titles):
        ax.set_title(t)
        ax.set_axisbelow(True)
        ax.grid(axis='y',color='#dce2e5',linewidth=.58)
    return f,axs
def save(f,name):
    f.savefig(FIG/(name+'.pdf'),bbox_inches='tight',pad_inches=.034,metadata={'CreationDate':None,'ModDate':None})
    plt.close(f)
def lattice():
    pop=pd.read_csv(ROOT/'data/audit_truth.csv.gz')
    data=pd.concat([pd.read_csv(ROOT/f'data/panel_{k}.csv.gz') for k in ['A','B']])
    pre=data[data.time<0].groupby(['row','col']).Y.mean().reset_index()
    x,y,v=pre.row.to_numpy(),pre.col.to_numpy(),pre.Y.to_numpy()
    a=np.full((N,N),np.nan);a[x,y]=v
    l,dx,dy,_=discover(x,y,v)
    ids=labels(x,y,l,dx,dy)
    full=labels(*np.indices((N,N)),l,dx,dy)
    dense=np.bincount(ids,minlength=(N//l)**2)[full]/(l*l)
    typ=pop.type.to_numpy().reshape(N,N)
    f,ax=plt.subplots(1,3,figsize=(6.55,2.52))
    f.subplots_adjust(left=.012,right=.988,top=.86,bottom=.14,wspace=.11)
    ramp=LinearSegmentedColormap.from_list('ink',['#d5e5e3','#4c9a98','#102d43'])
    ramp.set_bad('#ffffff')
    scales=[(a,ramp,-2,2,[-2,0,2],['−2','0','2']),
            (dense,'cividis_r',0,1,[0,.5,1],['0','0.5','1']),
            (typ,ListedColormap(['#d5e5e3','#4c9a98','#102d43']),-.5,2.5,
             [0,1,2],['+1.30','−0.25','−3.40'])]
    titles=['A   Pretreatment mean','B   Retained fraction','C   True effect offset']
    for i,(arr,cmap,lo,hi,ticks,ticktext) in enumerate(scales):
        cur=ax[i]
        p=cur.imshow(arr,interpolation='nearest',vmin=lo,vmax=hi,cmap=cmap)
        cur.set_title(titles[i],fontsize=9.0)
        cur.set_xticks([]);cur.set_yticks([])
        for sp in cur.spines.values(): sp.set_visible(True);sp.set_linewidth(.45)
        if i==1:
            for j in np.arange(dx,N,l): cur.axhline(j-.5,lw=.36,color='white',alpha=.8)
            for j in np.arange(dy,N,l): cur.axvline(j-.5,lw=.36,color='white',alpha=.8)
        cb=f.colorbar(p,ax=cur,orientation='horizontal',pad=.052,fraction=.048,aspect=24)
        cb.set_ticks(ticks,labels=ticktext)
        cb.ax.tick_params(labelsize=7.8,length=1.5,pad=2)
        cb.outline.set_linewidth(.3)
    save(f,'lattice')

def response():
    t=pd.read_csv(OUT/'summary_curves.csv')
    f,axs=blank(['A   Observed compliers','B   Source compliers'],2.92)
    for a,method,color,band in zip(axs,['selected','calibrated'],[teal,rust],[shade,'#f2d9c8']):
        v=t[(t.method==method)&(t.variable=='theta')]
        lin=t[(t.method==method)&(t.variable=='linear')]
        a.fill_between(v.grid,v.q05,v.q95,facecolor=band,alpha=.86,edgecolor='none',label='5th–95th percentiles')
        a.axhline(0,color='#9daab2',linewidth=.7)
        a.plot(v.grid,v.truth,color=ink,lw=2.1,label='Truth')
        a.plot(lin.grid,lin['mean'],color=steel,ls=':',label='Mean linear fit')
        a.plot(v.grid,v['mean'],color=color,ls=(0,(4,2)),lw=1.7,label='Mean spline fit')
        a.set(ylim=(-3,3.05),xlim=(0,1),xticks=[0,.25,.5,.75,1],yticks=[-3,-2,-1,0,1,2,3],xlabel='Baseline characteristic $s$')
    axs[0].set_ylabel('Complier effect')
    h,l=axs[0].get_legend_handles_labels()
    f.legend([h[i] for i in [1,3,2,0]],[l[i] for i in [1,3,2,0]],ncol=4,frameon=False,
             loc='lower center',bbox_to_anchor=(.515,-.092),columnspacing=1.3,handlelength=2.1)
    # Match the legend across panels by using common ink and a common tint.
    axs[1].collections[0].set_facecolor(shade)
    axs[1].lines[-1].set_color(teal)
    save(f,'response')

def bootstrap():
    z=pd.read_csv(OUT/'summary_boot.csv',dtype={'method':str})
    d=pd.read_csv(OUT/'summary_delete.csv')
    f,(a,b)=blank(['A   Coverage of 95% intervals','B   Effect of deleting neighbours'],2.72)
    x=np.arange(7)
    a.axhline(.95,color=steel,ls=':',lw=1.15)
    for key,label,col,style,m in [('mean_cover','Pooled',teal,'-','o'),('pointwise','Spline',ink,'--','s')]:
        v=z[key].to_numpy()
        yerr=1.96*z['mcse_coverage' if key=='mean_cover' else 'mcse_pointwise'].to_numpy()
        a.errorbar(x,v[:7],yerr=yerr[:7],color=col,ls=style,lw=1.3,marker=m,ms=3.65,capthick=.8,elinewidth=.8,capsize=1.5,label=label)
        a.errorbar([7.4+(.09 if col==ink else -.09)],[v[7]],yerr=[yerr[7]],color=col,marker=m,ms=4,capsize=2,elinewidth=.9)
    a.set(ylim=(.58,1.01),yticks=[.6,.7,.8,.9,.95,1.],xticks=[*x,7.4],xticklabels=['1','2','4','8','12','16','24','Fit'],
          xlabel='Block side or fitted partition')
    a.axvline(6.7,color='#bdcbd3',lw=.8)
    a.yaxis.set_major_formatter(PercentFormatter(1,0))
    a.legend(loc='lower right',frameon=True,framealpha=1.,edgecolor='white')
    b.axhline(1,lw=.9,color=steel,ls=':')
    for col,name,color,style,m in [('effect_ratio','Wald ratio',teal,'-','o'),('rf_ratio','Reduced form',ink,'--','s'),
                                  ('fs_ratio','First stage',rust,':','^')]:
        b.plot(d.side,d[col],color=color,ls=style,marker=m,ms=3.7,label=name,lw=1.5)
    b.set(xlabel='Side of deleted window',ylabel='Spatial / random RMS change',
          xticks=[2,4,8,12,16,24],ylim=(.92,2.06),yticks=[1,1.25,1.5,1.75,2])
    b.legend(loc='center right',bbox_to_anchor=(1,.355),frameon=True,framealpha=1.,edgecolor='white',fontsize=7.8)
    save(f,'resampling')

def scales():
    t=pd.read_csv(OUT/'summary_scores.csv').query("design=='main'").set_index('score')
    choices=pd.read_csv(OUT/'scores.csv').query("design=='main'")
    f,(a,b)=blank(['A   Moving-block variance','B   Estimated side length'],2.75)
    for nm,lab,col,mark,ls in [('wald','Wald',ink,'o','-'),('spline','Spline',teal,'s','--'),('first','First stage',rust,'^',':')]:
        y=t.loc[nm,['v'+str(x) for x in SCALES]].to_numpy(dtype=float)
        a.plot(SCALES,y,marker=mark,color=col,label=lab,ms=3.8,ls=ls)
    a.set(xlabel='Side of moving block',ylabel='Variance / site variance',ylim=(.78,3.8),xticks=[1,4,8,12,16,20,24],yticks=[1,1.5,2,2.5,3,3.5])
    a.legend(loc='upper left',frameon=False)
    p=choices.query("score=='spline'").estimate.value_counts(normalize=True).reindex(CAND,fill_value=0)
    idx=np.arange(len(CAND))
    bars=b.bar(idx,p,color=[teal if v==8 else '#8b9fad' for v in CAND],width=.73)
    b.set(ylim=(0,.60),xticks=idx,xticklabels=CAND,yticks=[0,.15,.30,.45,.60],xlabel='Fitted side from spline scores')
    b.yaxis.set_major_formatter(PercentFormatter(1,0))
    for j in [3,4,5]:
        b.text(j,p.iloc[j]+.015,f'{100*p.iloc[j]:.1f}%',ha='center',fontsize=8.1)
    save(f,'scale')

def distributions():
    a=pd.read_csv(OUT/'summary_curves.csv')
    f,ax=blank(['A   Effects by event time','B   Distribution of post means'],2.64)
    for j,(k,title,yl) in enumerate([('post','Period since encouragement','Complier effect'),('cdf','Threshold $y$','Change in probability')]):
        b=ax[j]
        b.axhline(0,color='#87929e',lw=.8)
        for jj,(m,lab,color,mark,ls) in enumerate([('selected','Observed',teal,'o','-'),('calibrated','Source',rust,'s','--')]):
            v=a[(a.method==m)&(a.variable==k)]
            b.plot(v.grid,v.truth,lw=1.7,color=color,ls=ls,label=lab)
            b.scatter(v.grid,v['mean'],s=20,facecolors='white',edgecolors=color,linewidth=1.1,marker=mark,zorder=3)
        b.set(xlabel=title,ylabel=yl,xticks=v.grid)
    ax[0].legend(frameon=False,loc='lower left',fontsize=7.8)
    ax[1].yaxis.set_major_formatter(PercentFormatter(1,0))
    ax[1].set(yticks=[-.2,-.1,0,.1,.2])
    save(f,'distribution')

if __name__=='__main__':
    lattice(); response(); bootstrap(); scales(); distributions()
