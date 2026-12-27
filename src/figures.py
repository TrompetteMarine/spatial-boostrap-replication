"""Figures and numerical rows. Reads only documented summary files."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
OUT = Path(__file__).resolve().parents[1]/'results'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8.6,'pdf.fonttype':42,
    'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,
    'axes.linewidth':.6,'axes.edgecolor':'#8493a3','xtick.major.size':2.3,
    'ytick.major.size':0.,'axes.labelcolor':'#24394a','text.color':'#122636',
    'xtick.color':'#334a5a','ytick.color':'#334a5a'})
ink,blue,rust,grey = '#173044','#126383','#ad472d','#768790'
df = pd.read_csv(OUT/'intervals.csv')
chron = df.query('normalized and scheme=="later"')
names = ['Temperature','Precipitation','Unemployment']
fig,axes = plt.subplots(1,3,figsize=(6.15,3.04),sharex=True)
fig.subplots_adjust(left=.077,right=.985,top=.845,bottom=.18,wspace=.50)
table = []
for ax,name in zip(axes,names):
    z = chron[chron.name==name]
    sel = z[z.method=='signed'].sort_values('end')
    y = np.arange(len(sel))[::-1]
    ax.set_title(name,fontsize=9.0,weight='bold',loc='left',pad=8)
    ax.axvline(1,lw=.9,color=rust,zorder=1,ls=(0,(3,1.8)))
    ax.hlines(y,.745,1.255,color='#e1e7eb',lw=.48,zorder=0)
    ax.hlines(y,sel.lo/sel.W,sel.hi/sel.W,color=blue,lw=1.6)
    for endpoint in [sel.lo,sel.hi]:
        ax.scatter(endpoint/sel.W,y,marker='|',s=14,lw=1,color=blue)
    ax.set_yticks(y,sel.end.astype(str),fontsize=7.6)
    ax.set_xticks([.8,1.,1.2],['0.8','1.0','1.2'])
    ax.set_xlim(.74,1.26)
    ax.set_ylim(-.75,9.7)
    values = [z[z.method==method].width.sum()/sel.W.sum() for method in ('absolute','direct','signed')]
    values.append(np.median(sel.width/sel.W))
    table.append(name+' & '+' & '.join(f'{v:.3f}' for v in values)+r'\\')
fig.text(.53,.032,'Interval endpoint / observed block variance',ha='center',size=8.5)
fig.savefig(OUT/'chronology.pdf',metadata={'CreationDate':None,'ModDate':None})
fig.savefig(OUT/'chronology.png',dpi=180)
plt.close(fig)
(OUT/'intervalrows.tex').write_text('\n'.join(table)+'\n')
# Portable data for sensitivity checks and the text
values = []
for name in names:
    for label in ('all','without_2020') if name=='Unemployment' else ('all',):
        z = chron[(chron.name==name)&(chron.method=='joint')]
        if label!='all':z = z[z.end!=2020]
        values.append([name,label,z.W.max()/z.W.sum(),z.width.sum()/z.W.sum(),
                       (z.width/z.W).median(),z.raw_error.sum()/z.W.sum(),z.corrected_error.sum()/z.W.sum()])
pd.DataFrame(values,columns='channel dates largest_share aggregate_ratio median_ratio raw corrected'.split()
             ).to_csv(OUT/'decomposition.csv',index=False,float_format='%.11g')
# Diagnostics for the replication report
s = pd.read_csv(OUT/'irregular.csv')
fig,axes = plt.subplots(1,2,figsize=(7.1,3.0))
fig.subplots_adjust(left=.19,right=.98,top=.76,bottom=.17,wspace=.19)
cats = [(96,'white'),(512,'white'),(96,'decay'),(512,'decay')]
for j,(method,color,sym,lab) in enumerate([('absolute',grey,'s','Absolute'),('paired',blue,'o','Signed'),
                                             ('omit_aux_error',rust,'^','Omit auxiliary uncertainty')]):
    sub = s[s.method==method].set_index(['m','law']).loc[cats]
    y = np.arange(4)[::-1]+(1-j)*.16
    for ax,val in zip(axes,[100*sub.hit,sub.width/sub.truth]):
        ax.scatter(val,y,c=color,s=21,marker=sym,label=lab,zorder=3)
for ax in axes:
    ax.set_ylim(-.46,3.46)
    ax.set_yticks(range(3,-1,-1))
    ax.grid(axis='y',color='#d9e3eb',lw=.7)
axes[0].set_yticklabels(['White   96','White 512','Decay   96','Decay 512'])
axes[1].set_yticklabels([])
axes[0].axvline(95,color=ink,lw=.8,ls='--')
axes[0].set_xlim(0,105)
axes[0].set_xlabel('Simultaneous coverage (%)')
axes[1].set_xscale('log')
axes[1].set_xlabel('Mean length / true variance')
axes[0].set_title('A    Coverage',loc='left',size=10,weight='bold')
axes[1].set_title('B    Relative length',loc='left',size=10,weight='bold')
fig.legend(*axes[0].get_legend_handles_labels(),ncol=3,frameon=False,loc='upper center')
fig.savefig(OUT/'irregular.png',dpi=180)
plt.close(fig)
