# Estimating the Variance of a Spatial Sum from Bootstrap Summaries

Replication package for Gabriel L.S. Bontemps. The study asks what can be learned about an aggregate when the available record contains only bootstrap variances. It covers exact recovery, variance estimation with a reference archive, and the number of totals needed for useful intervals.

[Real releases](docs/releases.md) · [Simulation design](docs/report.md) · [Rates](docs/rates.md) · [Audits](docs/audit.md) · [Population intervals](docs/moments.md) · [Data sources](data/SOURCES.md)

![Thirty published Boulder variances and two distinct compatible synthetic panels](results/boulder.svg)

The Boulder example uses the **variance column alone**. Both synthetic records fit all 30 entries at published precision. The separate mean column and the original weather model supply additional information.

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
| `python reproduce.py` | Regenerate all 24 outputs in `results/` and check numerical identities and printed results. |
| `python reproduce.py --audit` | Also replay 20,500 baseline intervals, 600 audit rows and 360 moment designs independently. |
| `python reproduce.py --check --audit` | Replay against the archived outputs without overwriting them. |

The full run takes a few minutes on a typical development machine. The [input](SHA256DATA) and [output](SHA256RESULTS) digests protect the archived bytes. Numerical checks permit specified tolerances for platform-dependent floating-point operations. For an exact comparison on a matching host, run `git diff --exit-code -- results` after regeneration.

## Find a result

| Question | Outputs | Implementation and checks |
|---|---|---|
| What survives a seasonal block release? | [Boulder variances](results/boulder.csv) and [fit sensitivity](results/boulder_fits.csv) | [Calculations](src/applications.py) and [exact checks](tests/application_checks.py) |
| Does an archive residual help predict an official release? | [Canadian holdout](results/lfs_holdout.csv) and [summary](results/lfs_summary.csv) | [Extraction](tools/extract_lfs.py) and [independent calculation](tests/application_checks.py) |
| Which layouts identify the total? | [NOAA](results/network.csv) and [BLS](results/states.csv) | [Exact arithmetic](src/layout.py) and [kernel tests](tests/checks.py) |
| How do intervals respond to drift? | [Grid and irregular simulations](results/simulations.csv) | [Methods](src/methods.py), [experiments](src/simulate.py) and [replay](tests/replay.py) |
| How does replication affect risk? | [Initial](results/rates.csv) and [extended](results/rates_extended.csv) designs | [Generator](src/rates.py) and [independent checks](tests/rate_checks.py) |
| What does Table 1 measure? | [Population coverage](results/moments.csv), 50,000 draws for each empirical law | [Generator](src/moments.py), [decimal checks](tests/moment_checks.py) and [replay](tests/moment_replay.py) |
| What do historical panels show? | [Blocks](results/blocks.csv) and [reconstruction errors](results/historical.csv) | [Construction](src/panels.py) and [raw-data validation](tests/raw_panels.py) |
| What does a larger audit buy? | [Audit report and figure](docs/audit.md), 100,000 random audits per fixed-panel design | [Generator](src/audits.py), [BLS certificate](tests/bls_certificate.py) and [replay](tests/audit_replay.py) |

The two real releases illustrate different information losses. The NOAA and BLS releases are constructed benchmarks. Only the controlled sampling laws support direct coverage comparisons.

## Citation and maintenance

Use [CITATION.cff](CITATION.cff) for author and repository metadata and include the exact commit from `git rev-parse HEAD`. [Source notes](data/SOURCES.md) give the required acknowledgments. Inputs, generated results and synthetic test fixtures are kept separate.

For changes, run the full audit, check the diff, and update the manifests only for reviewed file changes. Code style uses `ruff==0.17.8` with `ruff check` and `ruff format --check`. The two optional scripts in [tools](tools) document how to rebuild the Canadian extract and search for a Boulder witness. The frozen inputs support verification without either step.
