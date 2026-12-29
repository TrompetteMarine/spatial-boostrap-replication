# Estimating the Variance of a Random Field Total from Bootstrap Summaries

Replication package for Gabriel L.S. Bontemps. When a producer retains only bootstrap variances, can an analyst recover the variance of a field total? The paper asks how many records must be audited for intervals of useful length.

| Manuscript | Reproduce | Read |
|---|---|---|
| Section 5.1 · US Treasury yields | [Annual variances and bounds](results/treasury.csv) | [Two-site design](docs/treasury.md) |
| Section 5.2 · US wages, Table 1 | [Six wage comparisons](results/wage_comparison.csv) | [Rounding and ranks](docs/economics.md) |
| Section 5.3 · Covariance drift, Table 2 | [Coverage and mean length](results/simulations.csv) | [Grid experiment](docs/report.md#2-grid-experiment) |

[Data sources](data/SOURCES.md) · [Lean checks](verification/README.md) · [Additional analyses and figures](docs/supplement.md)

The Treasury and wage summaries are constructed from the published data. For the 249 changes in two- and ten-year yields in 2024, the variance of the average change is 31.89 squared basis points. The separate variances allow values from 2.62 to 32.65. Combining the pooled and singleton variances recovers the answer exactly before rounding, on all 994 dates across 2022–2025.

![Real hourly wage changes in the original econometric analysis and reconstructions from rounded windows](results/wage_comparison.svg)

At eight decimals, wide windows recover all 3,844 reference ranks from the Chernozhukov, Fernández-Val and Melly (2013) wage files. The local formula recovers two. Enforcing monotonicity removes the local reversal of women's median wage growth, but restores few exact ranks. The [sensitivity check](docs/supplement.md#monotonicity-and-rounding) compares the three rules.

## Reproduce

Use Python 3.12 in the repository root. The calculation runs offline after installation and requires no credentials. Keep Python assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python reproduce.py --check
python reproduce.py --audit
```

| Command | Scope |
|---|---|
| `python reproduce.py --check` | Verify both checksum manifests and check the archived calculations without writing results. |
| `python reproduce.py` | Regenerate all 32 outputs in `results/` and check numerical identities and printed results. |
| `python reproduce.py --audit` | Also replay 20,500 baseline intervals, 600 audit rows and 360 moment designs independently. |
| `python reproduce.py --check --audit` | Replay against the archived outputs without overwriting them. |

The full run takes a few minutes on a typical development machine. The [input](SHA256DATA) and [output](SHA256RESULTS) digests protect the archived bytes. Numerical checks permit specified tolerances for platform-dependent floating-point operations. For an exact comparison on a matching host, run `git diff --exit-code -- results` after regeneration.

## Verify the proofs

The [verification guide](verification/README.md) maps the manuscript to the exact Lean statements and lists the assumptions supplied by the written proofs. Run the new checks separately or include them in the default selection.

```sh
bash verification/check.sh Finance19
bash verification/check.sh Select19
bash verification/check.sh core
bash verification/check.sh all
```

`Finance19` checks the three two-site identities. `Select19` includes the four inequalities in `Boundary18` and a fifth check of the conditional coverage calculation. The [Lean proofs workflow](https://github.com/TrompetteMarine/spatial-boostrap-replication/actions/workflows/lean.yml) runs the core selection on proof changes. The numerical replication runs independently.

## Find a result

| Question | Outputs | Implementation and checks |
|---|---|---|
| Can the observed wage comparisons be recovered? | [Table 1](results/wage_comparison.csv) and [all percentiles](results/wage_comparison.svg) | [Calculations](src/wage_comparison.py) and [independent check](tests/economics_checks.py) |
| What do two resampling variances reveal about yields? | [Exact and rounded annual results](results/treasury.csv) | [Rational decoder](src/treasury.py) and [independent integer checks](tests/treasury_checks.py) |
| How much does monotonicity help? | [Rank counts and changes](docs/supplement.md#monotonicity-and-rounding) | [Exact arithmetic and isotonic checks](tests/wage_shape.py) |
| How does rounding affect wage recovery? | [Quantile matches](results/wages.csv) and [design comparison](results/economics.svg) | [Decoder](src/wages.py), [release construction](tools/extract_cfm.py) and [direct window integration](tools/check_cfm.py) |
| Does CPI calibration transfer? | [Held-out months](results/cpi_holdout.csv) and [errors](results/cpi_errors.csv) | [Computation](src/inflation.py), [source charts](tools/extract_cpi.py) and [external check](tools/check_cpi_srg.py) |
| Do sale totals match federal records? | [BOEM comparison](data/hpp_holdout.csv) | [Neighborhood bootstrap](tools/hpp.py), [new square releases](tools/hpp_holdout.py) and [checks for all three applications](tests/economics_checks.py) |
| What survives a seasonal block release? | [Boulder variances](results/boulder.csv) and [fit sensitivity](results/boulder_fits.csv) | [Calculations](src/applications.py) and [exact checks](tests/application_checks.py) |
| Does an archive residual help predict an official release? | [Canadian holdout](results/lfs_holdout.csv) and [summary](results/lfs_summary.csv) | [Extraction](tools/extract_lfs.py) and [independent calculation](tests/application_checks.py) |
| Which layouts identify the total? | [NOAA](results/network.csv) and [BLS](results/states.csv) | [Exact arithmetic](src/layout.py) and [kernel tests](tests/checks.py) |
| How do intervals respond to drift? | [Grid and irregular simulations](results/simulations.csv) | [Methods](src/methods.py), [experiments](src/simulate.py) and [replay](tests/replay.py) |
| How does replication affect risk? | [Initial](results/rates.csv) and [extended](results/rates_extended.csv) designs | [Generator](src/rates.py) and [independent checks](tests/rate_checks.py) |
| How do tails affect population intervals? | [Population coverage](results/moments.csv) and [length by audit size](results/coverage.svg) | [Generator](src/moments.py), [decimal checks](tests/moment_checks.py) and [replay](tests/moment_replay.py) |
| What do historical panels show? | [Blocks](results/blocks.csv) and [reconstruction errors](results/historical.csv) | [Construction](src/panels.py) and [raw-data validation](tests/raw_panels.py) |
| What does a larger audit buy? | [Audit report and figure](docs/audit.md), 100,000 random audits per fixed-panel design | [Generator](src/audits.py), [BLS certificate](tests/bls_certificate.py) and [replay](tests/audit_replay.py) |

The Boulder and Canadian releases illustrate other information losses. The NOAA temperature and BLS unemployment releases are constructed benchmarks. Only the controlled sampling laws support direct coverage comparisons.

## Citation and maintenance

Use [CITATION.cff](CITATION.cff) for author and repository metadata and include the exact commit from `git rev-parse HEAD`. [Source notes](data/SOURCES.md) give the required acknowledgments. Inputs, generated results and synthetic test fixtures are kept separate.

For changes, run the full audit, check the diff, and update the manifests only for reviewed file changes. Code style uses `ruff==0.17.8` with `ruff check` and `ruff format --check`. Optional [source extraction scripts](tools) reproduce the economic inputs. For original archive downloads and audit commands see the [source notes](data/SOURCES.md) and [auction protocol](docs/auctions.md).
