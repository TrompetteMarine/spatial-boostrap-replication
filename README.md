# Estimating the Variance of a Random Field Total from Bootstrap Summaries

Replication package for Gabriel L.S. Bontemps. When a producer saves bootstrap variances, can a reader recover the variance of a total? A summary can bound the squared total without revealing it. The distinction determines how many original records must be reopened for useful confidence intervals.

## Reproduce the paper

| Study | Question | Outputs |
|---|---|---|
| [§5.1 · US Treasury yields](docs/treasury.md) | Which pair of summaries preserves the variance of the average yield change? | [Annual variances and sharp ranges](results/treasury.csv) |
| [§5.2 · US wages](docs/wages.md) | Can rounding hide an observed wage increase? | [Table 1](results/wage_comparison.csv) · [Precision study](results/wage_summary.csv) · [Individual ranks](results/wage_ranks.csv) |
| [§5.3 · Sector shocks](docs/sectors.md) | Can an archive correct for a change in portfolio risk? | [Table 2 with Monte Carlo errors](results/sectors.csv) |

We construct the two empirical releases from published inputs. The Treasury and wage examples measure recovery against known empirical quantities. Only the simulation evaluates repeated-sample coverage. The [Lean guide](verification/README.md) lists the mathematical statements checked separately.

Use Python 3.12 from the repository root. After installation, the main experiment runs offline.

~~~sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python reproduce.py --audit
~~~

This regenerates five CSVs and a figure in a temporary directory, compares them with the [saved digests](SHA256RESULTS) and runs the independent checks below. It leaves the repository unchanged. Use **python reproduce.py --check** to verify just the saved [inputs](SHA256DATA) and results, or **python reproduce.py --check --audit** to audit the saved results. Run with assertions enabled. Exact file comparisons use the [pinned packages](requirements.txt) on Linux with Python 3.12.

## What changes when the summaries change?

**Treasury yields.** For 249 daily changes in 2024, the empirical variance of the average change in the two- and ten-year yields was 31.89 squared basis points. Saving two separate variances leaves a range from 2.62 to 32.65. Saving the pooled variance and the variance across maturities recovers the answer exactly.

**Wage growth.** Both designs recover all 3,844 observed quantile ranks in Chernozhukov, Fernández-Val and Melly (2013) at full precision. At four decimals the observed 5.40% rise at the men's 90th percentile survives when the probability of drawing both groups is one third. At one hundredth the recovered increase is zero. A match means agreement with the benchmark. A certificate means the rounding bounds alone establish the rank.

![Matched and certified wage ranks by precision and probability of drawing both groups](results/wage_precision.svg)

**Portfolio variance.** In 2,000 trials, sector-specific shocks and a common shock each doubled the variance. The corrected interval covered in every trial of the first case and missed in every trial of the second when the allowed drift was zero. In the second case an externally justified allowance of two gave 99.8% coverage and increased mean length from 0.829 to 4.450.

## Independent checks

- [Treasury](tests/treasury_checks.py) uses integer contrasts to check all 994 changes and annual endpoints. The [data note](docs/treasury.md#source-data) links the four official files.
- [Wages](tests/wage_checks.py) checks 46,128 rank predictions and rounding bounds using integer arithmetic, and verifies all 72 percentile comparisons. The package contains aggregate readings, grid labels and reference ranks. To recreate these inputs, download the [original Econometric Society archive](https://www.econometricsociety.org/publications/econometrica/2013/11/01/inference-counterfactual-distributions/supp/10582_data_and_programs_0.zip) separately and run the command below. The [generator](tools/wage_release.py) verifies the archive digest before reading it.
- [Sectors](tests/sector_checks.py) reconstructs all 16,000 intervals using pairwise contrasts and numerical inversion of the gamma distribution.

~~~sh
python reproduce.py --audit --wage-source /path/to/10582_data_and_programs_0.zip
~~~

## Lean checks

Run a single module, the paper selection or the full inventory. The first run downloads the pinned Lean and mathlib environment. The four [new identities](verification/Proofs/Release21.lean) check the weighted wage release, its inversion, the group residual and the three-firm example. They complement the written identification, probability and coverage arguments.

~~~sh
bash verification/check.sh Release21
bash verification/check.sh core
bash verification/check.sh all
~~~

For earlier versions, [revision f969223eaa7c](https://github.com/TrompetteMarine/spatial-boostrap-replication/tree/f969223eaa7c04379a8afc64e30e7eee620a91c5) preserves the complete previous replication package, including its inputs, programs and supplementary figures. Use the commit printed in the version of the paper being reproduced.
