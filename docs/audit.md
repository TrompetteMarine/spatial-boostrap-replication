# How many target totals should be audited?

On the NOAA and BLS panels the answer depends on the estimand. For a **population variance**, the chi-square pivot is exact under independent centred Gaussian replicates. For a **recorded panel mean**, the spatial readings already bound each missing squared total. Auditing the largest bounds first makes a large difference on the BLS data.

![Audit inclusion, coverage and length curves](../results/audit.svg)

Markers show multiples of 12. Lines connect sampled budgets. The BLS shaded range is proved below. Only the middle panel measures repeated-sample population coverage. The dashed curve on the right is the common expected pivot length divided by the target mean. The coloured curves there are guaranteed interval lengths for the recorded panels. The sensitivity panel ends at 108 fields.

## 1. What is observed?

Start with the exact [monthly fields](../data/SOURCES.md) and [time splits](report.md) of the archived reconstructions. NOAA's 1,092 station scores use differences for ten disjoint year pairs in 2001–2020. A field corresponds to one month of one pair. Its date gives the second year. The 48 BLS scores are equal-weighted changes in state unemployment rates, January 2015 through December 2024. The BLS statistic is not a national unemployment rate. There are 120 target fields in each design. The exploratory sensitivity panel removes the twelve **differences dated in 2020**, leaving 108. January 2021 still uses December 2020. Training samples have 240 NOAA and 336 BLS fields.

We emulate the release by hiding the squared normalized total $W_i=(\sum_j X_{ij})^2/n$. The monthly spatial windows remain visible. Neither agency is assumed to operate this release. For the direct audit retain the single additional scalar $V_k=\sum_{i\in A_k}W_i$ over a prespecified or independently drawn set of $k$ distinct replicate indices. For the retrospective experiment only, all totals are available to score the method.

The following experiments answer different questions.

| Experiment | Estimand | Randomness | Interpretation |
| --- | --- | --- | --- |
| [Fixed panel](../results/audit_fixed.csv) | Recorded mean $\bar W_N$ | Uniform subset without replacement | How often a Gaussian interval contains this particular mean |
| [Whole blocks](../results/audit_blocks.csv) | Same | Every subset of 12-field blocks | Sensitivity to clustering of the audit |
| [Two sampling laws](../results/audit_models.csv) | $\theta=E W$ | New iid replicates at calibrated second moments | Population coverage under each specified law |
| [Drift](../results/audit_drift.csv) | $d=\lvert\theta-z\rvert$ | Both samples redrawn | Joint coverage and cost of learning a signed allowance |
| [Ranked audit](../results/audit_priority.csv) | Recorded mean $\bar W_N$ | None | Deterministic enclosure conditional on all released windows |

The observed series may exhibit seasonality, changing distributions or serial dependence. None of these experiments estimates coverage for future calendar years.

## 2. A scalar level audit

Write $q_p(k)$ for a lower-tail chi-square quantile. The direct 95% interval is

$$I_k = [V_k/q_{.975}(k),\ V_k/q_{.025}(k)].$$

For independent centred Gaussian fields, $V_k/\theta$ has $k$ chi-square degrees of freedom when $\theta>0$. At zero use the singleton zero. Under any of the three sampling schemes with positive target mean $m$, $E V_k=km$, so the **expected relative length** is exactly

$$R_k=k\{1/q_{.025}(k)-1/q_{.975}(k)\}.$$

Here $m$ is the fixed panel mean or the population expectation as appropriate. Equal expected lengths do not imply equal coverage. Median and 5th/95th percentile lengths and Monte Carlo standard errors appear in the CSV files. The median relative length at $k=48$ was 0.864 on NOAA and 0.154 on BLS, despite $R_{48}=0.865$. Length is in squared temperature or squared percentage-point units before normalization.

| $k$ | Expected relative length | NOAA inclusion | BLS inclusion | BLS excluding 2020 |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 2.211 | 94.950% | 11.518% | 74.434% |
| 24 | 1.326 | 96.354% | 0.004% | 79.383% |
| 48 | 0.865 | 98.511% | 0% | 88.139% |
| 72 | 0.688 | 99.653% | 0% | 96.218% |
| 96 | 0.588 | 99.985% | 79.815% | 99.622% |
| 120 | 0.522 | 100% | 100% | — |

The inclusion percentages above are from 100,000 independent permutations per panel. The sample values at $k=96$ differ slightly from the exact BLS rate of 80%. All sizes share prefixes within a draw. The maximum pointwise Monte Carlo standard error is 0.159 percentage points. Zero counts alone cannot establish impossibility.

Even if the full panel had been drawn from the Gaussian model, the interval and the full-panel mean share fields. Before conditioning on a particular panel, $V_k/\sum W_i$ then has a Beta$(k/2,(N-k)/2)$ law for $k<N$, by independence of the audited and remaining sums. Its probability between $q_{.025}(k)/N$ and $q_{.975}(k)/N$ is the overlap benchmark. At $N=120,k=48$ this is 98.87%. At a census the recorded mean is known and the inclusion rate is one. The pivot still has positive length because it targets a population quantity.

For a second fixed-panel design enumerate all nonempty subsets of complete year pairs or years. There are 1,023 choices in each full panel and 511 in the shorter one. At $k=48$, the counts were 210/210, 0/210 and 0/126 respectively. The nominal pivot has no guarantee for either fixed-panel design.

## 3. Why the BLS interval misses

April 2020 contributes $p=20912329/23531933=0.8886787583$ of the full BLS sum of squares. Therefore $V_k/\bar W_N$ is at most $120(1-p)=13.358549$ without April, and at least $120p=106.641451$ with it. For $26\le k\le80$ the lower critical point is at least 13.843905 (rounded) and the upper point is at most 106.628568 (rounded). **No possible subset can hit.** For $92\le k\le120$ the interval contains the recorded mean exactly when April is audited. The probability is $k/120$ under uniform sampling.

The first $k$ reaching 95% here is 114. For $26\le k\le113$ omission of April alone ensures more than 5% misses. For smaller $k$ one can select only low-energy months with probability greater than 5%. The [rational check](../tests/bls_certificate.py) uses the ten smallest months at $k=1$, the 80 smallest for $k=2,3$ and the 110 smallest for $4\le k\le25$. It compares the largest possible such sum with the lower quantile in each range and uses exact combinations. Even-degree CDFs are bounded by rational Taylor sums with a bounded remainder. [Independent inversion](../tests/audit_replay.py) also constructs at least one hitting subset at each size outside 26–80. These thresholds apply to this panel and this 95% pivot only.

## 4. Population coverage at matched second moments

For each role separately let $X$ contain its observed scores as rows and $S=X^\top X/m$. We use the uncentred second moment deliberately. One model draws independent $N(0,S)$ fields, allowing singularity. The other draws observed rows uniformly **with replacement** and gives each a fresh fair sign. Both laws are centred and have covariance $S$. The sign leaves every quadratic reading invariant, so the code skips it. This comparison varies the distribution while holding all quadratic expectations fixed, including the true $\theta$ and drift. It does not model chronological dependence.

In 100,000 direct audits per panel and budget, Gaussian coverage ranged from 94.844% to 95.096%. Coverage under the independent empirical law was as follows.

| $k$ | NOAA | BLS | BLS excluding 2020 |
| ---: | ---: | ---: | ---: |
| 12 | 93.731% | 11.251% | 72.028% |
| 24 | 94.016% | 0.520% | 74.473% |
| 48 | 94.246% | 0.001% | 75.771% |
| 96 | 94.315% | 32.978% | 76.689% |
| 120 | 94.315% | 37.108% | — |

At $k=120$ sampling with replacement is still random. Two or more April draws always miss on BLS. The probability of exactly one is $(119/120)^{119}$. To check the simulation independently, let $M(t)$ be the mean of $\exp(tW_i/\sum W_j)$ over the 119 other months and let $a,b$ be the two critical points divided by 120. With zero April draws, the conditional hit probability is at most $M(72)^{120}\exp(-72a)$. With one April draw, the conditional miss probability is at most $M(47)^{119}\exp[-47(b-p)]$. This places true coverage under this artificial law between 36.924% and 36.942%. The simulation standard error is about 0.153 percentage points.

## 5. Does the audit learn drift?

The target here is the signed correction in the paper at 1,600 km. Set $z=E_T T_{1600}+E_A(W-T_{1600})$ and $d=\lvert\theta-z\rvert$. The scaled reconstruction in [the historical report](report.md) has a different estimand. The true $(\theta,d)$ values from the matched second moments are approximately $(867.224,16.398)$ for NOAA, $(40.854,2.559)$ for BLS, and $(0.26753,0.00868)$ after excluding 2020.

We redraw both samples 4,000 times for each law and panel, with the original archive and target counts. The first $k$ target replicates are audited. Split the failure budget equally. Let $[l,h]$ be the **97.5%** pivot and $[L,R]$ the band for $z$ obtained by adding the two paired intervals in Proposition 2, each with $\beta=0.00625$. Use

$$U=\max(|l-R|,|h-L|).$$

On their common event $U\ge d$. We count that event and the weaker event $U\ge d$ separately. Feeding $U$ back gives $[\max(0,L-U),R+U]$, which always contains the pivot. Use the direct 95% interval when only the level matters.

| Panel and law, $k=48$ | Joint hits | $U\ge d$ | Mean $U/\theta$ | Mean 97.5% pivot length / $\theta$ | Mean length after reuse / $\theta$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| NOAA Gaussian | 3,898 | 4,000 | 1.73 | 1.01 | 3.79 |
| BLS Gaussian | 3,901 | 4,000 | 1.69 | 1.01 | 3.77 |
| NOAA empirical | 3,883 | 4,000 | 1.78 | 1.01 | 3.88 |
| BLS empirical | 0 | 3,995 | 6.98 | 0.99 | 13.65 |

The Gaussian upper bound covered in every run, but was conservative. The empirical BLS row shows why reporting only the upper-bound hit rate can conceal severe failure of the joint construction. For the fixed-panel diagnostic in the first CSV, $z$ is instead the known combination of recorded averages, held fixed throughout the masks. Its endpoint calculation uses the direct 95% pivot without a second random band.

## 6. A guaranteed alternative for the recorded panel

For a fixed field, let $Y$ be its total in a uniformly translated window divided by $\sqrt n$, $c=(4800/12000)^2$ and $p_0$ the fraction of empty window origins. Then $E Y^2=cQ_{4800}+c^2W$. Cauchy–Schwarz on occupied origins gives $c^2W\le(1-p_0)E Y^2$, hence

$$0\le W_i\le C_i=B Q_{4800,i},\qquad B\ge (1-p_0)/(p_0c).$$

An exact sweep over the printed coordinates verifies the **rounded-up** choices $B=5.555$ (NOAA) and $4.443$ (states). For any audited set $A$, retain $V=\sum_{i\in A}W_i$. The interval

$$[V/N,\ (V+\sum_{i\notin A} C_i)/N]$$

contains the recorded mean for every panel. Choosing the $k$ largest $C_i$ minimizes its width among sets of that size by an exchange argument. This is optimal for this particular bound. It need not use all available information. The ordered choice uses no hidden total. It assumes retrospective access to the selected fields or a second pass. **Do not apply the random-audit chi-square pivot to this selection.**

| Panel | Width / recorded mean at 12 | At 48 | At 96 | First $k$ with width at most 10% of the positive lower endpoint |
| --- | ---: | ---: | ---: | ---: |
| NOAA | 1.979 | 0.491 | 0.0398 | 83 |
| BLS | 0.00881 | 0.00126 | 0.000096 | 3 |
| BLS excluding 2020 | 0.603 | 0.123 | 0.00483 | 54 |

The 10% threshold is an illustrative, retrospective precision rule. Its denominator is observable as the audit proceeds. The CSV includes all integer budgets, the date added, both endpoints and the expected width of the same bracket under uniform selection. The result is deterministic even for serially dependent records. It makes no statement about a future population variance.

## 7. Exact reproduction

Use the [root commands](../README.md). Code is in [audits.py](../src/audits.py). For the random experiments the sizes are 1, 2, 4, 8, multiples of 12 through $N$, and $N-1$. The ordered audit also includes zero. The [SVG generator](../src/audit_figure.py) uses standard Python. Use monthly rows in chronological order. Within each experiment budgets are paired prefixes, and comparisons across budgets have dependent Monte Carlo errors. All reported confidence levels are pointwise in a prespecified $k$.

The generator is NumPy PCG64. Add index 0, 1 or 2 for NOAA, BLS or the sensitivity panel respectively to each seed.

| Experiment | Base seed and calculation |
| --- | --- |
| Fixed | 27012600. Sort independent uniform keys within each row. |
| Direct empirical | 27012700. Independent integer indices in $[0,N)$. |
| Direct Gaussian | 27012800. Squared standard normals times $\theta$. |
| Gaussian drift | 27013000 for archive and 27013100 for target. Use factor $X^\top/\sqrt m$ for NOAA and a lower Cholesky factor of $S$ for states. Draw normals in batches of 40 experiments and evaluate both forms on the same latent vectors. |
| Empirical drift | 27013200 for archive and 27013300 for target. Sample rows independently within role. |

Lengths are full endpoint differences. The quantiles use linear interpolation. Monte Carlo standard errors are the standard deviation of length divided by the square root of the number of runs, or the binomial plug-in formula for a hit proportion. They measure simulation error only. At zero observed failures the plug-in standard error is zero and should not be read as proof of perfect performance. The output files store summaries to eleven significant digits. The underlying computations use double precision except where the checks use rational arithmetic.
