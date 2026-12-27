"""Plot measured site coordinates and the complete fixed-scale results."""
from pathlib import Path
import pandas as pd
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
P=Path(__file__).resolve().parent
M=P.parent/'manuscript'
df=pd.read_csv(P/'stations.csv').query('primary')
sc=pd.read_csv(P/'by_scale.csv').query("design=='primary' and period=='test'")
plt.rcParams.update({'font.family':'serif','font.size':9,'axes.spines.right':False,
        'axes.spines.top':False,'axes.labelsize':9,'pdf.fonttype':42,'axes.linewidth':.6,
        'xtick.major.size':2.5,'ytick.major.size':2.5,'axes.titlesize':10})
fig,(a,b)=plt.subplots(1,2,figsize=(6.3,2.77),gridspec_kw={'width_ratios':[1.16,1]})
fig.subplots_adjust(left=.01,right=.983,top=.81,bottom=.23,wspace=.31)
for t,cl,lab in [(False,'.65','Other retained'),(True,'.08','High availability')]:
    p=df[df.sensitivity==t]
    a.scatter(p.x,p.y,c=cl,s=3.1,marker='o',label=lab,lw=0)
a.set_aspect('equal',adjustable='datalim')
a.set_xlim(-2550,2550)
a.set_axis_off()
# Scale bar uses the same projected distances as the estimator.
a.plot([-2280,-1280],[-1320,-1320],c='k',lw=.8)
a.text(-1780,-1250,'1,000 km',fontsize=8,ha='center',va='bottom')
a.set_title('(a) Reporting locations',pad=9)
a.legend(loc='upper center',bbox_to_anchor=(.5,-.06),frameon=False,ncol=2,
         handletextpad=.1,columnspacing=.45,markerscale=1.6,fontsize=8)
b.axhline(1,lw=.75,c='.3',ls='--')
for data,marker,greys,ls,lab in [('ratioT','o','.08','-','Temperature'),('ratioP','s','.33','-.','Precipitation')]:
    g=sc[sc.method=='three'].sort_values('s')
    b.plot(np.arange(len(g)),g[data],c=greys,marker=marker,ms=4.2,mfc='white' if marker=='s' else greys,lw=1,ls=ls,label=lab)
b.set_xticks(np.arange(len(g)),[str(int(x)) for x in g.s],fontsize=8)
b.set_yticks([0,.25,.5,.75,1,1.25],['0','.25','.50','.75','1','1.25'],fontsize=8)
b.set_ylim(-.03,1.26)
b.set_title('(b) Three widths, 1981–2020',pad=9)
b.set_ylabel('Estimate / reference')
b.set_xlabel('Smallest width (km)',labelpad=2)
b.legend(loc='upper left',frameon=False,fontsize=7.6,handlelength=1.6,labelspacing=.32,borderaxespad=.12)
fig.savefig(M/'stations.pdf',metadata={'CreationDate':None,'ModDate':None})
plt.close(fig)

data=pd.read_csv(P/'evaluation.csv').query("design=='primary'")
with open(M/'fieldrows.tex','w') as f:
    for m,label in [('independent','Sites alone'),('historical','Earlier period'),('one','One square'),('cut','Direct cutoff'),('graph','Graph weights'),('three','Three squares')]:
        v=data[data.method==m].set_index('target')
        assert v.s.nunique()==1
        print(label,'&',f"{v.loc['T','evaluation']:.3f}",'&',f"{v.loc['P','evaluation']:.3f}",'&',f"{v.loc['matrix','TP']:.2f}",'&',f"{v.loc['matrix','evaluation']:.3f}",r'\\',file=f)
with open(M/'stressrows.tex','w') as f:
    g=pd.read_csv(P/'gaussian.csv').query('s==1.5')
    for scenario,title in [('finite','Pairs'),('mild',r'Decay, $0.5$'),('strong',r'Decay, $1.5$'),('common','Common shock')]:
        v=g[g.scenario==scenario].set_index('method')
        print(title,'&',f"{v.target.iloc[0]:.3f}",'&',f"{v.loc['three','bias']:.3f}",'&',' & '.join(f"{v.loc[m,'rmse']:.3f}" for m in ['one','three','cut','graph']),r'\\',file=f)
