# Learning the bias of spatial bootstrap variances from auxiliary fields

This is the replication repository for iteration I003. Start with the [four-page computational report](results/Sensor_Bootstrap_I003_Report.pdf) and the [research and reproduction notes](docs/report.md). Data, programs, per-draw records, summary tables and figures are included. The two latest simulation designs distinguish the price of learning a covariance tail from the cost of a change that the window release cannot reveal.

![Coverage and length at irregular state locations](results/irregular.png)

## Reproduce

Use Python 3.12 with assertions enabled. The tested versions are in [requirements.txt](requirements.txt). The calculations run locally without network access after dependencies are installed. Run these commands from the repository root in an isolated environment.

```bash
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python reproduce.py
```

The runner verifies every input digest, writes the current results into `results/`, checks the simulation summaries and independently reconstructs the historical results. It sets numerical library threads to one. Expect small floating-point differences between BLAS or platform versions. Record output in a fresh clone to preserve the supplied reference files.

| Command | Purpose |
|---|---|
| `python reproduce.py --check` | Check supplied outputs, analytical special cases, rank ties and both raw-to-result historical audits |
| `python reproduce.py` | Regenerate all current tables, figures, report and checks |
| `python legacy/run.py` | Regenerate earlier spatial, partition and multiscale diagnostics including 1,200 original panels |
| `python reproduce.py --legacy` | Run both suites |

The historical observations use a frozen NOAA, BLS and Census vintage. See [source files and definitions](data/SOURCES.md). The independent implementation in [tests/independent.py](tests/independent.py) parses the primary data again. Audit outputs are created under `results/independent/`.

## Results by question

| Question | Method and outputs |
|---|---|
| What is the effect of local versus common shocks? | [Grid code](src/gaussian.py), [summaries](results/gaussian.csv), [paired draws](results/draws.csv.gz) |
| What if a learned correction is treated as exact? | [Irregular code](src/irregular.py), [summaries](results/irregular.csv), [paired draws](results/irregular_draws.csv.gz) |
| What happens to recorded blocks? | [Reconstruction](src/history.py), [block moments](results/moments.csv), [scores](results/rank.csv), [intervals](results/intervals.csv), [summaries](results/historical.csv) |
| Where do the paper exhibits come from? | [Figure and table code](src/figures.py), [table rows](results/intervalrows.tex), [vector figure](results/chronology.pdf), [sensitivity](results/decomposition.csv) |
| How can I rebuild the complete computational report? | [Report generator](src/report.py), [detailed methods](docs/report.md) |
| What were the earlier experiments? | [Historical suites and protocols](legacy/README.md) |

Date-based performance is descriptive. Simultaneous random-mask coverage concerns a block's sign-symmetrized covariance, a different object from a process variance. The results are methodological and do not support financial decisions.
