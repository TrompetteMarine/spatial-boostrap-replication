# Recovering US wage quantiles from rounded bootstrap variances

Would a reader of the archived summaries detect the rise in the 90th percentile of men's hourly wages? The observed wage on the study grid went from 11.9732 in 1979 to 12.62 in 1988, an increase of 5.40%. Saving both variances to four decimal places produces 12.00 in each year when the draw of both groups has probability 0.01. Increasing that probability to one third recovers the increase at four places. At six places the rounding bound alone verifies both ranks for the latter design.

This is a controlled archiving experiment. We construct two releases from the data in [Chernozhukov, Fernández-Val and Melly (2013), *Inference on Counterfactual Distributions*](https://doi.org/10.3982/ECTA10582) (CFM) and check them against the authors' saved observed quantiles. The exercise concerns retention of information about sample quantiles. It does not evaluate counterfactual estimates, identify a union effect, or measure population coverage. A custodian who can freely choose the format could save the weighted distribution directly.

## Reproduce the comparison

Run from the repository root. Python 3.12 with the standard library suffices for the frozen inputs.

```sh
python -m src.wages --output /tmp/wage-results
diff results/wage_summary.csv /tmp/wage-results/wage_summary.csv
diff results/wage_comparison.csv /tmp/wage-results/wage_comparison.csv
diff results/wage_ranks.csv /tmp/wage-results/wage_ranks.csv
```

- `wage_summary.csv` counts exact rank matches, rounding certificates and absent point crossings for each design and precision.
- `wage_comparison.csv` gives observed and recovered hourly wages at the 10th, 50th and 90th percentiles. It computes the percentage change as 100 times the ratio of the two wages minus 100. The `both_certified` field requires certificates for both years.
- `wage_ranks.csv` reports every target, prediction, reference rank and pair of bounds. Ranks start at 1. A blank rank denotes a curve that never reaches the target.

The run checks that all exact reconstructions agree with CFM, every pair of bounds contains the CFM rank and all certified predictions match it. Do not disable Python assertions.

## What the archive retains

We treat each combination of sex and year separately. At a grid threshold, let $a$ and $b$ be the weighted counts at or below it for observations with CFM's `union` indicator equal to 0 and 1, each divided by the **same** total weight of that sex and year. Thus $F=a+b$ is the observed distribution, including both groups. The first draw selects $a$ or $b$ with equal probability. The second returns $a+b$ with probability $p$ and otherwise selects one group uniformly. Their conditional variances are

$$
Q_0=(a-b)^2/4,\qquad R_p=(1-p)Q_0+p(1-p)(a+b)^2/4.
$$

The reference release stores both designs as exact fractions in `data/wages/release.csv`. Each reconstruction uses only `q0` and **one** of `q_third` or `q_hundredth`, in threshold order. The other column plays no role. We round each reading separately to the nearest multiple of $10^{-d}$, breaking ties to even. All decoding arithmetic uses rational numbers.

For a target probability $t$, report the first index at which $S$ reaches $t^2$, where

$$
S=\frac{4[\widetilde R_p-(1-p)\widetilde Q_0]}{p(1-p)},\qquad
|S-F^2|\le E=\frac{4(2-p)}{p(1-p)}\frac{10^{-d}}{2}.
$$

With exact readings take $E=0$. The coefficient multiplying the rounding tolerance is 30 at $p=1/3$ and about 804 at $p=1/100$. The latter design subtracts two nearly equal variances. It can therefore lose information even when each entry is precise.

The first crossing of $S+E$ bounds the true rank from below. The first crossing of $S-E$ bounds it from above. Equality at a finite index certifies the rank before any comparison with CFM. The running maximum preserves first crossings even when rounding reverses the order of consecutive scores. We never replace a missing crossing with the last grid point. All point estimates cross in these data. At $p=1/100$, the lower curve fails to cross in 168 cases at three decimals and in 21 at four. Those ranks remain uncertified.

## What the comparison measures

For each sex we pool the years and evaluate weighted log-wage quantiles at probabilities 0.010 to 0.990 in steps of 0.001. Removing duplicate thresholds gives 470 distinct values for men and 465 for women. Each year uses the same grid for a given sex. These grids yield 1,870 pairs of readings per design. The 961 target probabilities from 0.020 through 0.980 for each sex and year give 3,844 comparisons. Several targets can share a grid point. The counts describe this fixed benchmark and are not independent trials.

| Saved decimals | Matched, one third | Certified, one third | Matched, one hundredth | Certified, one hundredth |
| --- | ---: | ---: | ---: | ---: |
| Exact | 3,844 | 3,844 | 3,844 | 3,844 |
| 3 | 1,588 | 102 | 379 | 0 |
| 4 | 3,016 | 1,560 | 769 | 0 |
| 5 | 3,712 | 3,254 | 2,395 | 911 |
| 6 | 3,831 | 3,759 | 3,539 | 2,665 |
| 8 | 3,843 | 3,843 | 3,837 | 3,826 |

At six places both designs match all twelve displayed wage levels. The rounding test certifies all twelve for one third and eight for one hundredth. Even at eight places the first design misses one target. At probability 0.023 for men in 1979 it selects rank 23, while CFM gives rank 24. The rounding bounds include both ranks.

## Rebuild the frozen inputs

Download the original [Econometric Society ZIP](https://www.econometricsociety.org/publications/econometrica/2013/11/01/inference-counterfactual-distributions/supp/10582_data_and_programs_0.zip) separately. Its README credits Nicole Fortin and the Current Population Survey extracts used by DiNardo, Fortin and Lemieux (1996). We include aggregate readings, grid values and reference indices only. The optional generator checks SHA-256 `fc23624fb148cdfd8f061a1bf0fbc0d38ccae645ebd789341187ac5d0cc89107` before reading the ZIP. We tested the generator with NumPy 2.3.5 and pandas 2.2.3.

```sh
work=$(mktemp -d)
python -m tools.wage_release /path/to/10582_data_and_programs_0.zip "$work/inputs"
diff -r data/wages "$work/inputs"
python -m src.wages --inputs "$work/inputs" --output "$work/results"
```

The generator reads only `wage`, `female`, `eweight` and `union` from `Data/un79rw.dta` and `Data/cps88.dta`. Following CFM's `Codes/data preparation.do`, it multiplies 1988 wages by 0.631 and stores the result at single precision. Scaling all survey weights by $2^{18}$ turns them into exact integers without changing proportions. The generator writes the readings and grid before opening `Results/men_logit` and `Results/women_logit`. It matches the first two columns of these Mata matrices to the pooled grids to within $10^{-12}$, then saves the observed indices in `reference.csv`.

The decoder opens `grid.csv` and `reference.csv` only after it has computed every predicted rank and certificate. Twelve decimal places in the log-wage labels suffice for the displayed levels and percentage changes. Label precision cannot affect rank selection.
