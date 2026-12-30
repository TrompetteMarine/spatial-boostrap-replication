# US Treasury yields

How much of the variation in the average of two yield changes can a reader recover from resampling variances? We construct alternative resampling summaries from the [published quotes](#source-data). The US Treasury supplies the rates. The summaries are ours.

## Annual results

Each observation is a pair of changes in the two- and ten-year yields between consecutive joint quotes within one calendar year. Each date pair receives equal mass. The variance uses the number of changes as its divisor. All entries except counts are in squared basis points.

| Year | Changes | Direct variance | Two readings | Pooled only | Separate only |
|---|---:|---:|---:|---:|---:|
| 2022 | 248 | 56.12 | 56.12 | [0, 74.05] | [4.25, 57.85] |
| 2023 | 249 | 65.16 | 65.16 | [0, 90.35] | [7.07, 66.48] |
| 2024 | 249 | 31.89 | 31.89 | [0, 42.04] | [2.62, 32.65] |
| 2025 | 248 | 23.30 | 23.30 | [0, 31.57] | [1.96, 24.10] |

In 2024 the separate readings leave almost the entire observed variance in doubt. Adding a singleton reading to the pooled reading recovers the direct variance exactly before rounding. The [annual CSV](../results/treasury.csv) pairs two-decimal display columns with exact fractions.

## What each release reveals

Let $x,y$ denote the two changes after centring each maturity within year. Write $V=E[(x+y)^2]/4$ for the variance of the average change, half the paper's normalised variance $\theta$. For a given day, let $Q_0$ be the variance of a uniform draw from the two singleton sums $x,y$. Let $Q_1$ be the variance of a uniform draw from $x,y,x+y$, counting each subset once even when values coincide.

- **Two readings.** The identity $(9/2)Q_1-3Q_0=(x+y)^2/4$ holds on every date. Averaging the left side gives $V$.
- **Pooled only.** Given $Q_1$, the squared average can range from zero to $(9/2)Q_1$. Opposite coordinates attain the lower endpoint and equal coordinates attain the upper endpoint.
- **Separate only.** Two fair draws compare each singleton to the full pair. Their variances are $y^2/4$ and $x^2/4$. The same magnitudes can produce opposite or equal signs. The bounds on $V$ are the averages of $(\lvert x\rvert-\lvert y\rvert)^2/4$ and $(\lvert x\rvert+\lvert y\rvert)^2/4$.

The ranges are sharp over centred real-valued laws sharing the distribution of the indicated readings. They describe the values consistent with a release, without a sampling coverage interpretation. At each reading choose an endpoint vector and multiply both coordinates by the same fair sign. Mixing these laws fills the interval. Additional restrictions on annual means, quote increments or kurtosis could narrow the ranges. This exercise compares finite empirical variances. It makes no claim about time-series coverage or bond returns.

## Replication

From the repository root with Python 3.12 and assertions enabled, run

```sh
python -m src.treasury
python -m tests.treasury_checks
```

The [generator](../src/treasury.py) uses rational arithmetic. The [independent check](../tests/treasury_checks.py) centres scaled integers using the change from the first quote to the last and computes the direct variance from every pair of uncentred moves. It checks all 994 identities, the exact annual results and the rounded numbers in the paper. Both steps also run under `python reproduce.py --audit` without changing the saved results.

## Source data

The US Department of the Treasury publishes [daily par yield curves](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/TextView?type=daily_treasury_yield_curve). The files below retain the original annual CSV downloads.

| File | Treasury download | Joint quotes |
|---|---|---:|
| [treasury/2022.csv](../data/treasury/2022.csv) | [2022 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2022/all?type=daily_treasury_yield_curve&field_tdr_date_value=2022&page&_format=csv) | 249 |
| [treasury/2023.csv](../data/treasury/2023.csv) | [2023 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2023/all?type=daily_treasury_yield_curve&field_tdr_date_value=2023&page&_format=csv) | 250 |
| [treasury/2024.csv](../data/treasury/2024.csv) | [2024 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2024/all?type=daily_treasury_yield_curve&field_tdr_date_value=2024&page&_format=csv) | 250 |
| [treasury/2025.csv](../data/treasury/2025.csv) | [2025 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2025/all?type=daily_treasury_yield_curve&field_tdr_date_value=2025&page&_format=csv) | 249 |

The generator reads the `Date`, `2 Yr` and `10 Yr` columns, sorts joint quotes within each year and multiplies the percentage rates by 100 to obtain basis points.
