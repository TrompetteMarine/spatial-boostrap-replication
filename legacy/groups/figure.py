"""Plot measured rates. Vector PDF uses the stored independent panel records."""
import pandas as pd
import numpy as np
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
P=Path(__file__).parent.resolve()
B=pd.read_csv(P/'B_summary.csv')
C=pd.read_csv(P/'C_panels.csv',keep_default_na=False)
plt.rcParams.update({'font.family':'serif','font.size':9,'axes.spines.right':False,
                     'axes.spines.top':False,'axes.labelsize':9,'pdf.fonttype':42,
                     'axes.linewidth':.65,'xtick.major.size':2.8,'ytick.major.size':2.8})
f,(a,b)=plt.subplots(1,2,figsize=(6.15,2.95),layout='constrained')
xs=np.arange(3)
def plot(ax,key,p,se,k):
    formats=[('o','-',.09),('s','--',.31),('^',':',.13),('D','-.',.44)]
    marker,ls,c=formats[k]
    ax.errorbar(xs+(k-1.5)*.045,np.asarray(p)*100,yerr=196*np.asarray(se),capsize=2,
                color=str(c),lw=1,markersize=4,elinewidth=.7,linestyle=ls,
                marker=marker,markerfacecolor='white' if k%2 else str(c),label=key)
for j,(col,title) in enumerate([('cut','All lags'),('three','Three widths'),('b9','One width'),('site','Sites')]):
    g=B[B.method==col]
    plot(a,title,g.cover,g.mcse,j)
for j,(reg,t) in enumerate([('fixed','Fixed'),('local','Local'),('mixed','Mixture'),('null','Null')]):
    g=C[C.regime==reg].groupby('N').ray.agg(['mean','sem'])
    plot(b,t,g['mean'],g['sem'],j)
for ax,k,yl,lim,tt in [(a,[32,64,128],'Coverage (%)',(72,100),'(a) Weak first stage'),(b,[24,48,96],'Side three selected (%)',(0,105),'(b) Width from the profile')]:
    ax.set_xticks(xs,list(map(str,k)))
    ax.set_xlim(-.18,2.18)
    ax.set_ylim(*lim)
    ax.set_ylabel(yl)
    ax.set_title(tt,fontsize=10,pad=6)
    ax.set_xlabel('Grid side')
    ax.grid(axis='y',color='.90',lw=.5)
    ax.legend(loc='upper center',bbox_to_anchor=(.5,-.26),ncol=2,fontsize=8,
              borderaxespad=0,frameon=False,handlelength=2.1,handletextpad=.4,columnspacing=1.1)
a.axhline(95,color='.45',lw=.7,ls='--',zorder=-1)
a.set_yticks([75,80,85,90,95,100])
b.set_yticks([0,20,40,60,80,100])
f.savefig(P.parent/'manuscript'/'experiments.pdf',metadata={'CreationDate':None,'ModDate':None})
