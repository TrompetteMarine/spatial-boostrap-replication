"""Generate the accompanying four-page replication report from the tabular outputs."""
from pathlib import Path
import pandas as pd
import numpy as np
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
import matplotlib
D = Path(__file__).resolve().parents[1]
OUT = D/'results'
W,H = A4
M = 44
A = W-2*M
navy = '#132D40'
teal = '#126383'
grey = '#415A69'
rule = '#C9D7DD'
light = '#F0F5F7'
rust = '#AC422D'
for name,file in [('Regular','DejaVuSans'),('Bold','DejaVuSans-Bold'),('Serif','DejaVuSerif')]:
    pdfmetrics.registerFont(TTFont(name,str(Path(matplotlib.get_data_path())/'fonts'/'ttf'/(file+'.ttf'))))
c = Canvas(str(OUT/'Sensor_Bootstrap_I003_Report.pdf'),pagesize=A4,invariant=1)
c.setTitle('Auxiliary fields and spatial bootstrap variance | Replication report')
c.setAuthor('Replication study')
def say(x,y,s,size=9,font='Regular',color=navy,right=False):
    c.setFillColor(HexColor(color))
    c.setFont(font,size)
    (c.drawRightString if right else c.drawString)(x,H-y,str(s))
def line(y):
    c.setStrokeColor(HexColor(rule))
    c.setLineWidth(.6)
    c.line(M,H-y,W-M,H-y)
def page(i,topic,title):
    say(M,41,'SPATIAL BOOTSTRAP    /    REPLICATION REPORT',9,'Bold',teal)
    say(W-M,41,topic.upper(),9,'Bold',grey,True)
    line(54)
    say(M,96,title,21,'Serif')
    line(795)
    say(M,813,'December 2026     /     I003     /     Computation and diagnostics',8,'Regular',grey)
    say(W-M,813,str(i)+'    /    4',8,'Bold',teal,True)
def para(y,s,size=10.1,color=grey):
    p = Paragraph(s,ParagraphStyle('copy',fontName='Regular',fontSize=size,leading=size*1.48,
                textColor=HexColor(color),spaceBefore=0,spaceAfter=0))
    _,h = p.wrap(A,700)
    assert y+h<790,(s,y+h)
    p.drawOn(c,M,H-y-h)
    return y+h+11
def sub(y,s):
    say(M,y+12,s,11.3,'Bold',teal)
    return y+21
def table(y,heads,rows,widths,ht=21,size=8.6):
    assert abs(sum(widths)-1)<1e-5
    for i,vals in enumerate([heads]+rows):
        if i%2==0:
            c.setFillColor(HexColor(navy if i==0 else light))
            c.rect(M,H-y-ht,A,ht,stroke=0,fill=1)
        x=M
        for j,(value,dx) in enumerate(zip(vals,widths)):
            col = '#ffffff' if not i else navy
            font = 'Bold' if i==0 else 'Regular'
            assert pdfmetrics.stringWidth(str(value),font,size)<A*dx-7,(value,A*dx)
            say(x+A*dx-6 if j>0 else x+6,y+.50*ht+.33*size,value,size,font,col,j>0)
            x+=A*dx
        y+=ht
    line(y)
    return y+12
def plot(y,file,w):
    from PIL import Image
    im = Image.open(OUT/file)
    h = w*im.height/im.width
    from reportlab.lib.utils import ImageReader
    c.drawImage(ImageReader(im),(W-w)/2,H-y-h,w,h)
    return y+h+10

g = pd.read_csv(OUT/'gaussian.csv').query('report=="all"')
irr = pd.read_csv(OUT/'irregular.csv')
d = pd.read_csv(OUT/'decomposition.csv')
C = pd.read_csv(OUT/'intervals.csv')
J = pd.read_csv(OUT/'rank.csv')
page(1,'01   Study design','What the archive can recover')
y = para(116,'The article studies the variance of a normalized spatial total. The target release contains moving-window variances. A complete auxiliary field also records the squared total. Their difference, after the three-width correction, isolates the signed contribution of distant pairs.',11.0,navy)
y = sub(y,'Two targets require different checks')
y = para(y,'For replicated Gaussian fields the target is a population variance. A confidence interval must pay for sampling variation in both samples and allow the stated change between populations. Independent windows drawn from one observed field do not count as additional fields.')
y = para(y,'For the two historical panels the benchmark is an average of twelve squared normalized totals. Hiding a block simulates a release restriction. The target block’s own window summaries are observed. The complete totals are revealed for evaluation only.')
y = sub(y,'Experimental record')
y = table(y,['Design','Sites','Fit or source','Evaluation','Unit'],[
    ['Complete grid','144','128 or 512','2,000 per size','Gaussian draw'],
    ['State locations','48','96 or 512','1,500 per cell','Gaussian draw'],
    ['NOAA','1,092','1941–1980','1981–2020','Year pair'],
    ['BLS','48','1977–2004','2005–2024','Year']],
    [.24,.10,.20,.25,.21])
y = para(y,'The state locations serve two roles. One experiment uses them as fixed coordinates with simulated data. The unemployment study uses recorded rates. Only the simulation has a known population covariance.')
y = sub(y,'Rules fixed before calculation')
y = para(y,'The grid and historical protocols came first. We specified the state-layout simulation after examining those outcomes to check the absolute tail learner directly. All simulations share draws across linked scenarios. Reported standard errors describe variation within a cell. Empty intersections count as misses and contribute zero length.')
y = sub(y,'Where to verify the numbers')
y = para(y,'The repository contains raw input files with SHA-256 digests, the protocols, all draw-level outputs and a second implementation for both historical panels. Run python reproduce.py to regenerate the study. Run python legacy/run.py separately for the earlier simulation suites.')
c.showPage()
page(2,'02   Gaussian fields','When the archive stops transferring')
y = para(115,'On the 12 by 12 grid, the source covariance is half the identity plus 1.5 times the projection onto constants. Each target field releases triples at base sides one and two. The archive and target samples have equal size m. All methods use a nominal 95% level.')
rows=[]
for m in [128,512]:
    for case,label in [('same','Same law'),('local','Local change'),('far_ignored','Shock ignored'),('far_allowed','Shock allowed')]:
        z=g[(g.m==m)&(g.scenario==case)].set_index('method')
        vals = [label+' · '+str(m),f'{z.truth.iloc[0]:.0f}']
        for key in ['paired','primitive','source_only']:
            row=z.loc[key]
            vals.append(f'{row.hit*100:.2f} / {row.width:.2f}')
        rows.append(vals)
y = table(y,['Scenario · m','Truth','Paired','Positive split','Source only'],rows,[.26,.10,.21,.22,.21],20,8.35)
y = para(y,'Entries show empirical coverage (%) / mean length. The first two procedures intersect both widths and the nonnegative axis. Source only is an exact chi-square interval for the source total, carried over without adjustment. Its target interpretation needs equal total variances.',9.2)
y = sub(y,'Local variation can change the total')
y = para(y,'Adding independent unit-variance effects on aligned two-by-two tiles raises the target from 2 to 6. Every changed pair lies within one grid step in each coordinate. Both signed corrections transfer exactly. The source-only interval misses in every draw.')
y = sub(y,'A common shock can escape all target readings')
y = para(y,'Adding three times the projection onto constants raises the target from 2 to 5. All window readings stay unchanged. Allowing three units of signed drift restores coverage with greater length. At m = 128 the positive split can conceal the violation simply because its intervals are wide.')
y = sub(y,'Accounting for replication')
y = para(y,'Each cell uses 2,000 draws with seed 260326. The paired method uses four signed forms and eight error allocations. The positive split uses ten slots, conservatively counting a repeated target width. The largest possible binomial Monte Carlo standard error is 1.12 percentage points. Zero observed misses are compatible with positive miscoverage.')
c.showPage()
page(3,'03   Irregular locations','The price of an absolute bound')
y = para(115,'At 48 state population centres we generated fields with either independent sites or unit diagonal and off-diagonal covariance 0.5 exp[−(u + v)/900]. Distances are in projected kilometres. There were 512 target replicates and 96 or 512 auxiliary replicates per draw.')
y = plot(y,'irregular.png',465)
y = para(y,'The dashed line is 95%. The right panel uses a logarithmic axis. Each cell has 1,500 draws. The same innovations are used across the two laws at each source size.',9.1)
rows=[]
for law in ['white','decay']:
    for m in [96,512]:
        z=irr[(irr.law==law)&(irr.m==m)].set_index('method')
        r=z.loc['absolute']
        rows.append([law.title()+' · '+str(m),f'{r.truth:.3f}',f'{r.tau1600:.3f}',f'{r.U1600:.3f}',f'{r.width:.2f}',f'{z.loc["paired","width"]:.2f}',f'{100*z.loc["omit_aux_error","hit"]:.1f}%'])
y = table(y,['Law · m','Target','Tail','Upper','Abs. length','Signed','Omit hit'],rows,
                    [.185,.115,.115,.125,.17,.14,.15],20,8.5)
y = para(y,'Tail is the true absolute covariance beyond 1,600 km. Upper is its average learned bound. The two length columns use all six widths. Omit hit gives coverage when the auxiliary correction is treated as exact. The tail envelope covered all distances on every draw.',9.2)
y = sub(y,'Conservatism and a failed shortcut')
y = para(y,'The two calibrated intervals covered every draw, sometimes with a length comparable to the parameter itself. Adding the auxiliary point estimate without a radius reduced coverage to 9.8% in the decay case with 96 auxiliary fields. The maximum within-cell Monte Carlo standard error is 1.30 percentage points.')
y = para(y,'Seed 26122603. The target sampling calculation receives 2.5% error probability and the auxiliary side receives 2.5%. The absolute learner covers both signs for every unordered pair. The signed learner uses one auxiliary correction per width.',9.4)
c.showPage()
page(4,'04   Historical blocks','Reconstruction across calendar time')
y = para(115,'The first ten evaluation blocks supply calibration scores. The last ten are processed chronologically at a nominal 90% level. Each panel covered all ten under the scaled joint score. Chronological order supplies no exchangeability guarantee.')
y = plot(y,'chronology.png',424)
y = para(y,'A line crossing one covers the revealed benchmark. Dates identify block ends. The weather series share one cutoff. Unemployment uses a separate cutoff.',9.1)
rows=[]
for row in d.itertuples():
    rows.append([row.channel if row.dates=='all' else 'Exclude 2020',*[f'{100*x:.2f}%' for x in (row.aggregate_ratio,row.median_ratio,row.raw,row.corrected)]])
y = table(y,['Series','Total ratio','Median','Raw error','Corrected error'],rows,[.25,.17,.15,.18,.25],20,8.6)
y = para(y,'Total ratio divides summed length by the sum of benchmarks. Median uses within-block ratios. Errors divide summed absolute errors at 1,600 km by the benchmark sum. Excluding 2020 is an exploratory check for unemployment only.',9.2)
y = sub(y,'Random masking and chronology answer different questions')
y = para(y,'In each pool of 20, the 95% rank counts give 19 joint successes. The misses were 1999–2000 for weather and 2005 for unemployment. The scaled signed and joint intersections coincided throughout. Unscaled chronology missed unemployment in 2020 with an empty set.')
y = para(y,'The 2020 unemployment benchmark was 406.13, inside [381.64, 448.82]. It supplied 99.4% of the ten-year sum. The scaled procedure uses contemporaneous summaries to capture its size. Using the fixed 2020 coordinates and revised statistical series makes this a retrospective comparison.',9.6)
c.showPage()
c.save()
