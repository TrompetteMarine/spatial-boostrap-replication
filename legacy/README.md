# Earlier experiments

Run `python legacy/run.py` from the repository root to regenerate all earlier experiments. This directory is separate from the current results. Python scripts use their own paths. Generated files stay inside this directory, including tables and plots in `manuscript`. No original panels have to be downloaded.

| Stage | Outputs and checks |
|---|---|
| `python legacy/run.py spatial` | USHCN primary and sensitivity results, observed pair bounds, lag and graph comparators, cancellation and padding, 4,000 draws for each of four Gaussian laws, figure and tables |
| `python legacy/run.py baseline` | Generates 1,200 main synthetic panels, re-estimation and bootstrap comparisons, scale, constant and mixing exercises, figures and regression tests |
| `python legacy/run.py groups` | Run after baseline. Reuses its regenerated outputs for the mask comparison. Adds 3,600 irregular overlapping panels, 12,000 weak or multiscale cases, matrix checks, plots and LaTeX rows |

Read the [main panels and mixture protocol](freeze/designs.md), [station protocol](freeze/field.md) and [Gaussian and field diagnostics](freeze/stress.md). References to the previous source tree in historical protocols are archival. The station reader now points to the common data directory and can suppress file output when called from the current study. The simulation generators and model parameters are unchanged.

The baseline concerns a synthetic clustered sensor experiment. It does not identify any parameters of US weather or labour markets. The earlier studies use different observation models, confidence targets and simulation denominators. They should not be pooled with the I003 estimates.
