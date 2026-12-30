# Estimating the Variance of a Random Field Total from Bootstrap Summaries

**Gabriel L.S. Bontemps** · Replication code and Lean checks

[![Replication](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/replication.yml/badge.svg)](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/replication.yml)
[![Lean proofs](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/lean.yml/badge.svg)](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/lean.yml)

Which bootstrap variances suffice to estimate the variance of a total? The paper separates exact recovery, finite expected length at each law and uniform control of expected length relative to the true variance.

The application uses US industry returns around 92 monetary policy announcements. A third standard error identifies the covariance of the direct and network effects under common resampling. With the 1992 input–output table and month-end weights, the range of network shares consistent with the nominal 95% test narrows from **57.5–93.1%** to **72.3–87.5%**. The first interval allows every covariance compatible with the component errors.

## Reproduce the results

Use Python 3.12 from the repository root. The numerical analysis uses the standard library and runs offline. The two commands below read the six published rows, recompute the CSVs, check all 36 endpoints by an independent bisection and verify the two-site calculations in Section 3.

~~~sh
python3 reproduce.py --check
python3 reproduce.py --audit
~~~

| Paper | Source | Results |
|---|---|---|
| Section 3 | [Two-site arithmetic](tests/independent.py) | Audit thresholds, expected length ratios and deterministic lower bound |
| Section 5 | [Six released rows](data/release.csv) and [extraction](data/read_release.py) | [Table 1](results/table1.csv), [estimates to ten decimals](results/results.csv) and [comparison plot](results/Network_Share.pdf) |
| Sections 2–5 | [Lean instructions and scope](verification/README.md) | [Statement inventory](verification/checks/targets.tsv) and [stock-return statements](verification/Proofs/NetworkShareTypes.lean) |

See the [source and methods](docs/stock-returns.md) for the original publication, rounding sensitivity, output columns and interpretation. The point estimates use the sum of the two published components. The paper’s 70% benchmark is approximate. The comparisons are marginal and do not test differences across models.

## Check the source and draw the figure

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
bash verification/check.sh NetworkShare
bash verification/check.sh all
~~~

The first command checks six statements for the application. The second runs the entire current inventory with Lean 4.19.0 and pinned Mathlib. The checker rebuilds the proofs, compares them with separately stated types and replays local declarations in the kernel. These checks cover selected steps. The reasoning connecting them and the empirical assumptions are given in the paper.

## Versions

Cite the full commit printed by `git rev-parse HEAD`. To reproduce the paper, check out the commit linked there before running the commands. [Earlier applications and their original environment](https://github.com/TrompetteMarine/spatial-boostrap-replication/tree/885cbd62ee94c5204157f0c03f9239a5a03e5ce1) remain available in Git history.
