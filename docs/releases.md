# What public bootstrap summaries reveal

## Boulder solar reflectors

Chan, Lahiri and Meeker (2004) studied the annual degradation of ECP-300A solar reflectors using predicted daily losses based on Boulder weather from November 1995 through August 2000. [Table 1 in the author manuscript](https://www.researchgate.net/publication/255569463_Block_Bootstrap_Estimation_of_the_Distribution_of_Cumulative_Outdoor_Degradation) prints the mean and variance of a seasonal bootstrap for each block length from 1 through 30 days. It does not list the individual annual totals. We ask what the **30 variances alone** determine, without using the separate means, plotted series, or the authors' dependence model. This is a question about the published summary. It makes no claim that the underlying records were destroyed.

![Published variances and two synthetic four-year records](../results/boulder.svg)

### From a release to a quadratic form

Partition a 365-day year into consecutive blocks of length $b$ starting on 1 January, shortening the last one if needed. Let $S_{yB}$ be the total for year $y$ and block $B$. Each block is independently resampled from the $m_B$ years covering it. The exact conditional variance of the bootstrap annual total is

$$V_b=\sum_B\frac{1}{m_B}\sum_{y\in B^*}(S_{yB}-\bar S_B)^2,$$

where $B^*$ denotes those years. This quadratic form follows by adding variances of the independent draws. The quadratic identification argument applies directly. The seasonal blocks have different kernels from translated spatial squares. The spatial extrapolation constants and coverage theorem require their own hypotheses.

### Two solutions for the observed variance vector

The archived [amplitudes](../tests/fixtures/boulder_contrast.csv) are synthetic and exact to eight decimal places. They vanish outside days 1–90 and 121–180. They sum to 0.28 on each segment. Use a daily baseline of 0.044 through day 180, 0.006 on days 181–364, and 0.032 on day 365. The annual sum of this baseline is 9.056. For each year add a multiplier times the two segments, reversing the sign of the second segment in the second construction.

Every block of length at most 30 meets at most one segment. Each active block ends by day 209, so the five years 1996–2000 supply all its observations. Every inactive block has zero variance. Reversing the second segment changes a block's deviation only by a sign and preserves every $V_b$ for every multiplier sequence.

With multipliers $(1,1,-1,-1,0)$ in 1996–2000 the two records have positive daily values below 0.088. For either sign, $V_b$ equals $4/5$ times the sum of squared block amplitudes. Both records match every [printed variance](../data/boulder.csv) to within $1.8\times10^{-8}$, below the four-decimal rounding tolerance of 0.00005. They do **not** reproduce the separately printed, width-dependent means.

| Quantity | Aligned signs | Reversed second segment |
|---|---:|---:|
| Synthetic annual totals in 1996–1999 | 9.616, 9.616, 8.496, 8.496 | 9.056 in each year |
| Centred empirical variance with divisor four | 0.3136 | 0 |
| Population variance under the independent multiplier law below | 0.25088 | 0 |

Take independent multipliers with probabilities $2/5,1/5,2/5$ at $-1,0,1$. Annual totals are $9.056+0.56U$ or $9.056$. Their variances differ by $0.56^2(4/5)=0.25088$ and the entire vector of observed bootstrap variances has the same law. Exact enumeration of all $3^5=243$ active year sequences gives probability 0.1536 of the displayed rounded vector under each law. The worst-case expected absolute error of any estimator using only those variances is at least 0.12544 by the triangle inequality. These are counterexamples over unrestricted dependence, not estimates of actual annual loss variance. They allow dependence beyond the ten-day lag used by the original authors.

### Bounding the missing quantity

For the four complete years put $D_4=\sum_y(A_y-\bar A)^2/4$, with $A_y$ the annual sum. Restricting a block to the four complete years and recentring can only decrease its sum of squared deviations. Cauchy–Schwarz across $J_b=\lceil365/b\rceil$ blocks then gives

$$D_4\le \frac54 J_b V_b.$$

Using the reported values plus 0.00005 for rounding gives the smallest such upper bound of **2.1831875**, at 30 days. This is a deterministic outer bound under the stated seasonal partition and exact conditional variance convention. The two constructed endpoints show that any interval enclosing every compatible $D_4$ has length at least 0.3136. Neither bound claims sharpness. All values here use raw annual sums. Divide by 365 for the normalized sum. Retaining the empirical annual dispersion itself would settle the sample question.

### Sensitivity to extrapolation

For comparison only, use the paper's approximate five-season correction $5V_b/4$ and regressor $365/b-1$. Extrapolate to zero by least squares. The linear fit uses the model in the source. The quadratic fit additionally cancels a squared boundary term. At 10, 20 and 30 days the respective estimates are **0.15016 and 0.23193**. Their rounding errors are at most 0.00014 and 0.00051. Using every printed width from 10 to 30 gives 0.16887 and 0.18461. The authors report 0.174 for a linear fit over 10–40, which uses additional unprinted values. The difference between fits illustrates sensitivity to the extrapolation model. It cannot be scored against an observed annual population variance.

[All widths and bounds](../results/boulder.csv) · [All eight fits](../results/boulder_fits.csv) · [Verification](../tests/application_checks.py)

### Rebuilding the construction

The [optional search](../tools/find_contrast.py) uses seed 42, solves the 30 quadratic constraints with two segment-sum constraints and adjusts the first amplitude of each segment after rounding. The default checks evaluate the supplied witness with rational arithmetic and explicitly resample the calendar blocks by their exact finite distributions. They do not rely on uniqueness or on the optimizer's stopping criterion.

```sh
OPENBLAS_NUM_THREADS=1 python tools/find_contrast.py candidate.csv
```

## Canadian Labour Force Survey

The [survey guide](https://www150.statcan.gc.ca/n1/pub/71-543-g/71-543-g2025001-eng.htm) identifies bootstrap weights as master-file variables available through research data centres. The public [Table 14-10-0287-01](https://www150.statcan.gc.ca/t1/tbl1/en/tv.action?pid=1410028701) instead reports averaged standard errors. Its metadata notes 16–18 and the [methodology](https://www150.statcan.gc.ca/n1/pub/71-526-x/2017001/chapt8-eng.htm) specify averaging over the previous twelve months. Squaring this average misses the within-window dispersion of standard errors. For nonnegative SEs a single unrounded mean $s$ implies only $s^2\le\overline{\mathrm{SE}^2}\le12s^2$ in isolation. Individual replicate squared totals are unavailable in that release.

We therefore test a narrower prediction problem. For each July release let $Y$ be the squared Canadian published SE and $T$ the sum of the ten squared provincial published SEs. Use levels, monthly changes and yearly changes for employment, unemployment and the labour force. Within each of these nine series, fit the average signed residual $Y-T$ over July 2016–2020. Add this fixed correction to $T$ for July 2021–2025. The Canadian value is held out for scoring. The annual spacing avoids counting repeated monthly entries as separate updates.

| Mean absolute percentage error | Provincial sum | Historical national mean | Sum with correction |
|---|---:|---:|---:|
| Employment level | 1.90% | 15.00% | 1.45% |
| Monthly employment change | 1.04% | 12.41% | 0.86% |
| Unemployment level | 1.02% | 19.52% | 1.92% |
| All 45 observations | 1.42% | 16.14% | 1.50% |

The correction improved four of nine series and increased the pooled error. This descriptive comparison uses the signed correction in the paper with a different proxy. The residual includes smoothing and rounding effects. It cannot be interpreted as a pure covariance correction. The national target is a published summary, not the unobserved mean variance. No independence or population coverage result is claimed.

[All observations](../results/lfs_holdout.csv) · [All series](../results/lfs_summary.csv) · [Source and attribution](../data/SOURCES.md)

Adapted from Statistics Canada, Labour force characteristics, monthly, seasonally adjusted and trend-cycle, Table 14-10-0287-01, July 2016–July 2025. This does not constitute an endorsement by Statistics Canada of this product.
