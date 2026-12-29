# Supplementary analyses and figures

For the three exercises in the paper see [Treasury yields](treasury.md), [wage quantiles](economics.md) and [grid coverage](report.md#2-grid-experiment). This guide collects sensitivity checks and additional experiments. The [replication instructions](../README.md) regenerate the figures and data offline from the archived inputs. Only the controlled reference laws give known population coverage.

## 1. Reconstructing the paper's wage comparison

[Table 1 output](../results/wage_comparison.csv) · [Calculation](../src/wage_comparison.py) · [Design and data](economics.md) · [All rounding levels](../results/wages.csv)

![Full observed quantile comparisons at eight decimals](../results/wage_comparison.svg)

**Figure S1.** Changes in hourly wages in 1979 dollars at 961 probabilities per sex. Each change is 100 times the ratio of the 1988 wage to the 1979 wage minus 100. The two years are evaluated on a common pooled grid within each sex. The steps show unsmoothed reconstructions. The wide curve coincides with the archived observed quantiles at every probability. The intermediate comparison appears in Table 1. The original replication archive supplies the weighted grid quantiles. The spatial bootstrap is a new calculation, separate from the original individual resampling and counterfactual analysis.

### Monotonicity and rounding

The raw local reconstruction has 695 adjacent decreases across the four squared distribution curves at eight decimals. We repeat the first-crossing calculation after either fitting a nondecreasing sequence by least squares or sorting the values in increasing order. Both rules give each threshold equal weight, separately by year and sex. Neither uses the archived ranks to fit the curve. For the rearrangement principle see [Chernozhukov, Fernández-Val and Galichon (2010)](https://doi.org/10.3982/ECTA7880).

| Reconstruction at eight decimals | Women's 10th percentile | Women's median | Exact ranks out of 3,844 |
|---|---:|---:|---:|
| CFM benchmark | −20.58% | +10.42% | 3,844 |
| Local, first crossing | +8.62% | −13.24% | 2 |
| Local, isotonic least squares | −11.63% | +17.77% | 136 |
| Local, increasing rearrangement | −3.33% | +8.04% | 120 |
| Wide, all three rules | −20.58% | +10.42% | 3,844 |

The counts pool 961 probability levels in each of four year-by-sex groups, including ties. Both sign reversals disappear after correction. The large difference in rank accuracy remains. At eight decimals the rounding bound certifies 3,843 wide ranks before inspecting the benchmark. The remaining rank matches empirically. Ten decimals certify all wide ranks. The local formula needs sixteen decimals among the precisions compared here to certify every rank.

Run `python tests/wage_shape.py` from the repository root or use the standard replication commands. The [check](../tests/wage_shape.py) uses rational arithmetic up to the crossing step. It verifies all cumulative residual inequalities for the isotonic projection, all printed comparison cells and the reported sensitivity. In the raw curves a crossing is the first grid point that meets or exceeds the squared probability. The running maximum permits a binary search without moving this crossing. The wide and local identities hold before rounding. This exercise measures numerical sensitivity. The [controlled grid experiment](report.md) treats the distinct problem of a common shock that remains invisible at full precision.

## 2. Inflation and other releases

![Wage recovery rates and CPI holdout results](../results/economics.svg)

**Figure S2.** Rank agreement and out-of-sample absolute error for a US inflation application. The [CPI comparison](economics.md) uses 36 reported geographic area bootstrap standard errors and a separate survey variance estimator. Earlier years supply a signed correction. Mean absolute error rises in 2006 and falls in 2007. Historical averaging performs best in the expanding 2007 comparison. Neither series measures a known population variance.

- [Offshore auctions](auctions.md) reproduce all 13,000 neighbourhood memberships and compare two newly constructed square designs with independently published federal lease totals. The original quasi-rent estimates remain unreconciled.
- [Boulder solar reflectors and the Canadian Labour Force Survey](releases.md) give an identification example and a further holdout. The Canadian correction improves four of nine series and slightly increases pooled error.

![Two annual trajectories compatible with thirty published block variances](../results/boulder.svg)

**Figure S3.** Two synthetic daily records agree with the seasonal variance column of the published Boulder table. Additional information such as the reported means can distinguish the records.

## 3. Precision and drift

[Simulation designs](report.md) · [Risk calculations and derivations](rates.md) · [Recorded panels](../results/historical.csv)

![Error as a function of sample size](../results/rates.svg)

**Figure S4.** Ordinary and rare-shock sampling on fixed layouts. The rare-shock distribution changes with the number of fields. Its covariance is fixed. The full unemployment panel still has a steeper follow-up slope than the limiting value of −1/3. The detailed report includes the Monte Carlo uncertainty and all samples.

For the Gaussian grid experiment, adding a common covariance component raises the target from two to five. In 2,000 trials the signed intersection misses in every trial at zero allowance and covers in every trial at allowance three. The mean length rises from 1.40 to 5.70. This comparison isolates the consequence of an invalid transfer restriction.

## 4. Audit design and heavy tails

![Finite-panel error, population intervals and recorded-month inclusion](../results/audit.svg)

**Figure S5.** The [audit study](audit.md) distinguishes sampling the recorded panel without replacement from repeated sampling of a population. It also examines whole blocks and targeted audits.

![Population interval coverage and expected length](../results/coverage.svg)

**Figure S6.** The [population study](moments.md) compares the Gaussian pivot and intervals calibrated to a known moment bound. Each row of the following table uses 50,000 independent trials at nominal 95% coverage. A signed field is drawn uniformly with replacement from the panel, then multiplied by a fair sign. The sign leaves its square unchanged. The reported lengths are expected lengths divided by the population variance.

| Reference law | Kurtosis bound | First feasible count | Gaussian coverage at 48 | Moment coverage at 48 | Relative moment length |
|---|---:|---:|---:|---:|---:|
| NOAA | 3.11 | 8 | 94.04% | 99.71% | 1.68 |
| BLS | 95.10 | 284 | 0.002% | Unbounded interval | Infinite |
| BLS excluding 2020 | 6.34 | 18 | 76.06% | 99.90% | 3.48 |

The exact unrounded bounds determine feasibility. The first count concerns honest coverage throughout the moment class with finite expected length at each law. A given finite empirical distribution can admit additional shortcuts if known. With Gaussian data matched to the two full panels in second moments, 100,000 trials gave pivot coverage of 95.04% and 94.97%. These experiments do not establish coverage for future dependent months.
