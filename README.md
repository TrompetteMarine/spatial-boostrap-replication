# Estimating the Variance of a Random Field Total from Bootstrap Summaries

**Gabriel L.S. Bontemps** · Replication code and Lean checks

[![Replication](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/replication.yml/badge.svg)](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/replication.yml)
[![Lean proofs](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/lean.yml/badge.svg)](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/lean.yml)

Which bootstrap variances suffice to estimate the variance of a total? The paper separates exact recovery, finite expected length at each law and uniform control of expected length relative to the true variance.

## Insurance audit

The current application uses a published insurance backtest with 327 insurer–line records and separately obtained Schedule P payments. We reproduce the archived bootstrap spreads, withhold outcomes and calculate coverage and expected length under sampling with replacement. The audit measures mean squared forecast error relative to the forecast. Its guarantee depends on a valid moment bound for that population.

| Paper | Replication |
|---|---|
| Section 3, Table 1 | [Two-site audit counts and lengths](insurance/counts.py) |
| Section 5, Table 2 | [Data sources and commands](insurance/README.md) and [coverage bounds](insurance/expected.txt) |
| Appendix | [Selected Lean checks and their scope](verification/README.md) |

Run these first two checks offline with Python 3.12. Follow the [insurance instructions](insurance/README.md) to fetch both sources and reproduce Table 2. Raw records are not redistributed.

~~~sh
python3 insurance/counts.py
python3 insurance/test_coverage.py
~~~

## Earlier stock-return application

The earlier application uses US industry returns around 92 monetary policy announcements. A third standard error identifies the covariance of the direct and network effects under common resampling. With the 1992 input–output table and month-end weights, the range of network shares consistent with the nominal 95% test narrows from **57.5–93.1%** to **72.3–87.5%**. The first interval allows every covariance compatible with the component errors.

### Reproduce the stock-return results

Use Python 3.12 from the repository root. The numerical analysis uses the standard library and runs offline. The two commands below read the six published rows, recompute the CSVs, check all 36 endpoints by an independent bisection and verify the two-site calculations in Section 3.

~~~sh
python3 reproduce.py --check
python3 reproduce.py --audit
~~~

| Paper | Source | Results |
|---|---|---|
| Section 3 | [Two-site arithmetic](tests/independent.py) | Audit thresholds, expected length ratios and deterministic lower bound |
| Earlier Section 5 | [Six released rows](data/release.csv) and [extraction](data/read_release.py) | [Table 1](results/table1.csv), [estimates to ten decimals](results/results.csv) and [comparison plot](results/Network_Share.pdf) |
| Sections 2–5 | [Lean instructions and scope](verification/README.md) | [Statement inventory](verification/checks/targets.tsv) and [stock-return statements](verification/Proofs/NetworkShareTypes.lean) |

See the [source and methods](docs/stock-returns.md) for the original publication, rounding sensitivity, output columns and interpretation. The point estimates use the sum of the two published components. The earlier paper’s 70% benchmark is approximate. The comparisons are marginal and do not test differences across models.

### Check the source and draw the figure

The optional source check requires Poppler. It checks the edition by SHA-256 and compares both panels of the working paper with the saved observations. Matplotlib is only needed for the figure.

~~~sh
curl -fL https://www.bostonfed.org/-/media/Documents/Workingpapers/PDF/2017/wp1715.pdf -o wp1715.pdf
python3 reproduce.py --source wp1715.pdf --audit
python3 -m pip install -r requirements.txt
python3 plot.py --check
~~~

Use `python3 reproduce.py --write` to rewrite the two CSV files and `python3 plot.py` to redraw the PDF. Figure rendering may differ across platforms. The check verifies the stored file digest and reports whether a fresh rendering matches byte for byte.

## Verify the mathematics

~~~sh
bash verification/check.sh TwoSites
bash verification/check.sh all
~~~

The first command checks three two-site identities. The second runs the entire current inventory with Lean 4.19.0 and pinned Mathlib. The checker rebuilds the proofs, compares them with separately stated types and replays local declarations in the kernel. These checks cover selected mathematical steps. The insurance reconstruction and numerical coverage checks use Python. The reasoning connecting them and the empirical assumptions are given in the paper.

## Versions

Cite the full commit printed by `git rev-parse HEAD`. To reproduce the paper, check out the commit linked there before running the commands. [Earlier applications and their original environment](https://github.com/TrompetteMarine/spatial-boostrap-replication/tree/885cbd62ee94c5204157f0c03f9239a5a03e5ce1) remain available in Git history.
