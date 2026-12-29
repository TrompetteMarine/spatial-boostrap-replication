# US Treasury yields

How much of the variation in the average of two yield changes can a reader recover from resampling variances? Section 5.1 constructs alternative releases from [daily Treasury par yields](../data/SOURCES.md#us-treasury-daily-par-yields). The Treasury supplies the quotes. We compute the resampling summaries.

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
- **Separate only.** Two fair draws compare each singleton to the full pair. Their variances are $y^2/4$ and $x^2/4$. The same magnitudes can produce opposite or equal signs. The bounds on $V$ are the averages of $(|x|-|y|)^2/4$ and $(|x|+|y|)^2/4$.

The ranges are sharp over centred real-valued laws sharing the distribution of the indicated readings. At each reading choose an endpoint vector and multiply both coordinates by the same fair sign. Mixing these laws fills the interval. Additional restrictions on annual means, quote increments or kurtosis could narrow the ranges. This exercise compares finite empirical variances. It makes no claim about time-series coverage or bond returns.

## Replication

From the repository root with Python 3.12 and assertions enabled, run

```sh
python src/treasury.py
python tests/treasury_checks.py
```

The [generator](../src/treasury.py) uses rational arithmetic. The [independent check](../tests/treasury_checks.py) centres scaled integers using the change from the first quote to the last and computes the direct variance from every pair of uncentred moves. It checks all 994 identities, the exact annual results and the rounded numbers in the paper. Both steps also run under the main replication command.
