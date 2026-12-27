# Estimating the Variance of a Spatial Sum from Bootstrap Summaries

This repository reproduces the numerical results in the paper. It includes the inputs, the two simulation designs, the historical reconstructions and independent checks. The [computational report](docs/report.md) gives the assumptions, seeds and calculations. The [data notes](data/SOURCES.md) identify the exact NOAA, BLS and Census releases.

## Reproduce

From the repository root, use Python 3.12 with assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python reproduce.py
```

All calculations run offline after installation. The default command validates the input hashes, regenerates the seven files in `results/`, checks the published numbers and interval identities, reads the original panels a second way and verifies both layout witnesses by exact arithmetic.

| Command | What it does |
| --- | --- |
| `python reproduce.py --check` | Check the supplied files without regenerating them. |
| `python reproduce.py --audit` | Regenerate all outputs and independently recompute all 20,500 intervals. |
| `python reproduce.py --check --audit` | Run the full audit against the archived outputs without overwriting them. |

## Locate a result

| Paper | Evidence | Implementation |
| --- | --- | --- |
| Identification and the four-width example | [Station coordinates](results/network.csv) and [state coordinates](results/states.csv) | [Exact layout calculation](src/layout.py) and [identity tests](tests/checks.py) |
| Table 1 and irregular simulation | [Coverage and length](results/simulations.csv), [grid draws](results/grid_draws.csv.gz) and [state draws](results/irregular_draws.csv.gz) | [Interval methods](src/methods.py), [simulations](src/simulate.py) and [independent replay](tests/replay.py) |
| Temperature and unemployment | [Block moments](results/blocks.csv) and [relative errors](results/historical.csv) | [Data construction](src/panels.py) and [independent extraction](tests/raw_panels.py) |

The historical calculations reconstruct observed second moments. Only the simulated experiments have a known population variance. Monte Carlo percentages refer to the displayed designs.
