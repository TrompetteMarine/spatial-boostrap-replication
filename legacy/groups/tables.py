from pathlib import Path
import pandas as pd
a=Path(__file__).parent.resolve()
m=a.parent/'manuscript'
B=pd.read_csv(a/'B_summary.csv')
C=pd.read_csv(a/'C_panels.csv',keep_default_na=False)
k={'three':'Three widths','site':'Sites','zone':'First zones','cut':'All lags','b9':'One width','vw':'Ratio Wald'}
with open(m/'overlap.tex','w') as f:
 for N,b in B.groupby('N'):
    if N>32:print(r'\addlinespace',file=f)
    for row in b.itertuples():
        c=f'{N}' if row.method=='site' else ''
        print(c,'&',k[row.method], '&',f'{row.mean:.3f} & {row.sem:.4f} & {row.rmse:.3f}' if row.method!='vw' else '-- & -- & --','&',f'{row.fail*100:.2f} & {row.cover*100:.2f} & {row.mcse*100:.2f}',r'\\',file=f)
with open(m/'scales.tex','w') as f:
 for N,b in C.groupby('N'):
    if N>24:print(r'\addlinespace',file=f)
    for label in ['fixed','local','mixed','null']:
        g=b[b.regime==label]
        print(str(N) if label=='fixed' else '', '&',label.capitalize(), '&',
            ' & '.join(f'{g[v].mean()*100:.1f} ({g[v].sem()*100:.1f})' for v in ['edge','ray','none']),r'\\',file=f)

