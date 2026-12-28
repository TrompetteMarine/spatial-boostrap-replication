# Estimating the Variance of a Spatial Sum from Bootstrap Summaries

This repository reproduces the numerical results in the paper. It includes the inputs, simulations, historical reconstructions, target audits and independent checks. The [computational report](docs/report.md) gives the assumptions, seeds and calculations. The [data notes](data/SOURCES.md) identify the exact NOAA, BLS and Census releases.

## Transfer rates and population intervals

The [replication study](docs/rates.md) varies the number of fields on fixed NOAA and BLS layouts. Under independent row resampling error declined roughly as the inverse square root of the sample size. Rare shocks slowed the decline. The [population intervals](docs/moments.md) show how the tail assumption changes the required audit size.

![Relative transfer errors at 1,600 km](results/rates.svg)

## Target audits

[Coverage and interval length by audit size](docs/audit.md) compares 100,000 random audits per design with exact block enumeration, matched Gaussian and empirical sampling laws and a guaranteed bound for the recorded panels. The [BLS proof](tests/bls_certificate.py) explains why every subset of 26 through 80 months misses the recorded mean under the Gaussian pivot. Historical inclusion and repeated-sample population coverage have different targets.

![Target audits by sample size](results/audit.svg)

## Reproduce

From the repository root, use Python 3.12 with assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python reproduce.py
```

All calculations run offline after installation. The default command validates the input hashes, regenerates the 19 files in `results/`, checks the published numbers and interval identities, reads the original panels a second way and verifies both layout witnesses by exact arithmetic.

| Command | What it does |
| --- | --- |
| `python reproduce.py --check` | Check the supplied files without regenerating them. |
| `python reproduce.py --audit` | Regenerate all outputs and independently recompute the 20,500 baseline intervals, 600 audit rows and 360 moment designs. |
| `python reproduce.py --check --audit` | Run the full audit against the archived outputs without overwriting them. |

## Locate a result

| Paper | Evidence | Implementation |
| --- | --- | --- |
| Identification and the four-width example | [Station coordinates](results/network.csv) and [state coordinates](results/states.csv) | [Exact layout calculation](src/layout.py) and [identity tests](tests/checks.py) |
| Grid and irregular simulations | [Coverage and length](results/simulations.csv), [grid draws](results/grid_draws.csv.gz) and [state draws](results/irregular_draws.csv.gz) | [Interval methods](src/methods.py), [simulations](src/simulate.py) and [independent replay](tests/replay.py) |
| Replication rates | [Risks](results/rates.csv), [slopes](results/rate_slopes.csv), [follow-up risks](results/rates_extended.csv) and [slopes](results/rate_slopes_extended.csv) | [Generator](src/rates.py), [figure](src/rate_figure.py) and [checks](tests/rate_checks.py) |
| Table 1 and moment thresholds | [Population intervals](results/moments.csv) | [Generator](src/moments.py), [checks](tests/moment_checks.py) and [independent replay](tests/moment_replay.py) |
| Temperature and unemployment | [Block moments](results/blocks.csv) and [relative errors](results/historical.csv) | [Data construction](src/panels.py) and [independent extraction](tests/raw_panels.py) |
| Audit design and stress tests | [Fixed](results/audit_fixed.csv), [blocks](results/audit_blocks.csv), [sampling laws](results/audit_models.csv), [drift](results/audit_drift.csv) and [priority](results/audit_priority.csv) | [Target audits](src/audits.py), [checks](tests/audit_checks.py), [independent replay](tests/audit_replay.py) and [figure](src/audit_figure.py) |

The historical calculations reconstruct observed second moments. Only the simulated experiments have a known population variance. Monte Carlo percentages refer to the displayed designs.
