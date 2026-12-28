# What can geography reveal about wages and prices?

![Effect of rounding and timing](../results/economics.svg)

## A published US inflation bootstrap

Shoemaker (2009, pp. 8–9) resampled the 38 CPI index areas as whole rows of current and lagged cost weights, with 4,000 draws for each of 36 months. Some areas group smaller cities. This is a geographic cluster bootstrap at one scale. The Bureau of Labor Statistics (BLS) used stratified random groups (SRG) for its regular variance estimate. [Sources, extraction and checks](../data/SOURCES.md).

Let $z_i$ and $y_i$ denote lagged and current cost weights. With multiplicities $N_i$, a resampled 12-month change in percentage points is

$$100\left(\frac{\sum_i N_i y_i}{\sum_i N_i z_i}-1\right).$$

Replace $y_i$ by $y_i+c z_i/100$ for every area. For positive $c$, all weights stay positive and every draw increases by $c$. The conditional bootstrap variance is identical. This holds for the same finite draws as well. A change to a final-year month leaves all observed lagged denominators intact. It follows that the released standard errors alone cannot determine the squared national change without further restrictions. This is a finite-sample shift argument about the ratio experiment.

The [monthly file](../data/cpi.csv) also gives independently published national CPI-U levels. The implied December 2007 change is 4.0813%. These levels supply the realized change. Its square and the sampling variance around that change are different targets.

### A chronological calibration test

Let $B_t$ be the area bootstrap SE squared and $R_t$ the regular SRG SE squared. For each calendar year after 2005, forecast the **released** $R_t$ from contemporaneous $B_t$ plus the mean of $R-B$ over earlier complete years. Use the same archive for all twelve months. This evaluates the paper’s additive archive correction through a proxy. The ratio design does not supply the moving-square kernels. A second baseline uses the historical mean of $R$ alone.

| Holdout | Training | Area | With correction | Historical mean |
|---|---|---:|---:|---:|
| 2006 | 2005 | 0.00672 | 0.00819 | 0.01330 |
| 2007 | 2005–06 | 0.00544 | 0.00391 | 0.00347 |
| 2007, sensitivity | 2006 | 0.00544 | 0.00385 | 0.01002 |

Entries are mean absolute errors in squared percentage points. The correction raises absolute error in 2006 and lowers it in 2007. The historical mean performs best in the expanding 2007 comparison. Root mean squared error falls against the area proxy in both years. The 2007 sensitivity reuses the same twelve months. Annual changes overlap, survey estimates share data and the graph has finite resolution. The comparison cannot establish performance under independent replication or population coverage.

[Monthly predictions](../results/cpi_holdout.csv) · [All losses](../results/cpi_errors.csv) · [Code](../src/inflation.py)

## A new spatial release with an external wage benchmark

Chernozhukov, Fernández-Val and Melly (2013, CFM) supply geocoded-by-state CPS wage files, national results and an individual bootstrap. Our new experiment releases exact conditional variances for translated square blocks. CFM did not publish these square summaries. The data contain 38,394 records from 1979 and 144,750 from 1988, covering all 50 states and DC. The two observed outcome columns from each sex-specific CFM results matrix supply the benchmarks. No counterfactual column enters the calculations.

### Construction and separation

1. Apply the original earnings weights and the 0.631 conversion of 1988 wages into 1979 dollars. For each sex, pool the two waves to reproduce the original evaluation grid of weighted log wage percentiles at probabilities 0.010 through 0.990 in steps of 0.001. Removing ties gives 470 thresholds for men and 465 for women. Conditional on this common grid, only its ordered indices are needed to decode quantile ranks.
2. Within each wave and sex, assign state $i$ the weight at or below threshold $t$ divided by the **national** weight for that wave and sex. Multiply this contribution by $\sqrt{51}$ to form $X_i(t)$. Then $W(t)=(\sum_i X_i(t))^2/51=F(t)^2$. This identity for observed nonnegative totals does not require centering.
3. Place each state at its 2020 Census population centre, a fixed design proxy. Project to equal-area coordinates, round to kilometres and use a padded torus of side 50,400 km. This side accommodates integer numbers of independent uniform windows at every width. For each of 1,870 threshold records, evaluate nine conditional variances by integer overlap areas. Scale by $10^{16}$ and round to the nearest integer, ties to even. Only then open the CFM results files to map their observed quantiles to grid indices.
4. The [decoder](../src/wages.py) takes only the ordered variance rows. It reconstructs squared CDFs and takes the **first** index reaching $p^2$ for each of the 961 probabilities from 0.020 to 0.980. It applies no smoothing or monotonicity correction. A running maximum gives exactly the first-crossing index even for noisy inputs. References and log wage values are read after rank prediction.

### What changes with design and rounding?

The first two positive pair distances are 29 and 58 km, and the maximum is 7,938 km. The local four-width identity uses 32, 40, 48 and 56 km inside the gap. The wide triple uses 8,400, 16,800 and 25,200 km, so every pair lies within its first scale. The intermediate triple starts at 4,200 km and has no such guarantee. All three are deliberate design choices. The wide identity is a positive control for a fully covered layout.

| Q decimals | Local matches | Local certified | Intermediate matches | Wide matches | Wide certified |
|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 0 | 2,696 | 3,113 | 1,600 |
| 6 | 11 | 0 | 2,862 | 3,832 | 3,765 |
| 8 | 2 | 0 | 2,865 | 3,844 | 3,843 |
| 10 | 2,541 | 935 | 2,865 | 3,844 | 3,844 |
| 12 | 3,812 | 3,654 | 2,865 | 3,844 | 3,844 |
| 14 | 3,843 | 3,840 | 2,865 | 3,844 | 3,844 |
| 16 | 3,844 | 3,844 | 2,865 | 3,844 | 3,844 |

A match compares one grid rank with its external CFM entry. Tied ranks recur. Counts are descriptive, with 3,844 entries in each column. The grid depends on both waves. Swapping the two summaries within each sex keeps this grid fixed and reduces full-precision wide matches to 10. Only 2,725 of the archived entries coincide with unrestricted weighted quantiles on the raw wage support.

For coefficients $a_j$, the pointwise absolute rounding error in a valid identity is bounded by $\sum_j |a_j|$ times the individual tolerance. Use half a unit at the 16th decimal and, when coarsening, add half a unit at the requested decimal. Coarsening rounds ties up. A crossing is certified when even the upper and lower envelopes cross first at the same finite index. This protects only against rounding. The intermediate design has structural error, so no certificate is issued. Monte Carlo error in an estimated variance would require a separate bound.

The wide design recovers the archived median wage changes of −4.86% for men and +10.42% for women in real terms. These are descriptive changes in observed outcomes. The replication exercises the deterministic recovery formulas, without estimating the sampling variance of a counterfactual.

[All designs and errors](../results/wages.csv) · [Release generator](../tools/extract_cfm.py) · [Independent cell integration](../tools/check_cfm.py) · [Rebuild the inputs](../data/SOURCES.md)

## A second benchmark from federal records

The [offshore auction study](auctions.md) reconstructs published neighborhood membership on 1,260 tracts. Two additional moving-square releases have separate administrative totals. The original paper's quasi-rent estimates remain unreconciled. The independent targets concern accepted bids.
