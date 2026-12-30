# Lean checks for random field totals

A resampling variance can bound a squared total without determining it. The
paper studies how this difference changes the number of records that need an
audit. These Lean files check individual mathematical steps. The statistical
claims also rely on the written arguments and the assumptions listed below.

## Run the checks

From the repository root, choose the scope of the run.

| Command | Selection |
|---|---|
| `bash verification/check.sh Release21` | Four identities for grouped releases, overlapping exposures and wage reconstruction |
| `bash verification/check.sh Finance19` | Three identities for the two-site releases and the Treasury example |
| `bash verification/check.sh Select19` | Four inequalities in `Boundary18` and the conditional coverage calculation |
| `bash verification/check.sh core` | Current paper, 128 comparisons across 30 proof modules |
| `bash verification/check.sh all` | Complete [inventory](checks/targets.tsv), 225 comparisons across 48 proof modules |

Replace the selection with any module name in the first column of the
inventory to check just its dependencies and that module. The numbers count
statement comparisons, including intermediate lemmas. They do not count
statistical theorems.

The default `core` run checks the [nine entry modules](checks/core.txt) and
their dependencies. The `all` run retains the earlier window designs,
calibration formulas and transfer experiments for reproducibility. The
current paper needs none of those designs or their assumptions.

Use **Actions → Lean proofs → Run workflow** to choose `core` or `all` on GitHub.
Pushes and pull requests touching `verification/` run it automatically.
The job summary lists matched declarations. It needs no datasets or write access.

Use Python 3.10+, Git, Bash and [elan](https://github.com/leanprover/elan).
With no Lake on x86-64 Linux, the script can install the checksum-pinned Lean
release locally using curl, tar and zstd. The first run uses network access
and several GB of space. The versions are [Lean 4.19.0](lean-toolchain) and
[mathlib at c44e0c8](lake-manifest.json). With dependencies already cached,
run `cd verification` and `lake env python3 checks/verify.py all`.
Set `WORKERS=1` on smaller machines.

## What the statements establish

| Paper | Formal steps | What the written proof supplies |
|---|---|---|
| Proposition 1 | [GapBridge](Proofs/GapBridgeTypes.lean) checks identification by the span condition. | The known covariance matrices of the resampling weights and the interpretation of the target. |
| Sections 2 and 5.1 | [Finance19](Proofs/Finance19Types.lean) expands the pooled variance, the separate variance and the reconstruction formula. | Uniform subset laws, the common centring sign and attainability of the endpoints. |
| Theorem 1 | [PrecisionBridge.observableUpper](Proofs/PrecisionBridgeTypes.lean) checks the upper limits. [Audit17](Proofs/Audit17Types.lean) checks the inclusion bound and divergence at equality. [Endpoint17](Proofs/Endpoint17Types.lean) controls the chance of an infinite upper endpoint on the signed family. | Construction of an observable upper bound, choice of the signed ray and coverage on that family. |
| Theorem 2, strict levels | [PrecisionBridge](Proofs/PrecisionBridgeTypes.lean) checks coverage and expected length for the upper rate. [Release17](Proofs/Release17Types.lean) checks the lower bound from equal readings. [FullRate](Proofs/FullRateTypes.lean) treats the rare-event lower rate when all totals can be recovered. [Joint17](Proofs/Joint17Types.lean) covers the ambiguous case. | Construction of the equal-reading pair and honesty on the alternative laws. |
| Theorem 2, equality | [Boundary18](Proofs/Boundary18Types.lean) checks inclusion, truncation, success and cost inequalities. [Select19](Proofs/Select19Types.lean) bounds the conditional miss probability over a finite partition. | Compactness, the bound on the number of components, measurable endpoints, the independent spare reading and the logarithmic integration. |
| Section 4, grouped readings | [Release21.residual and links](Proofs/Release21Types.lean) check the group variance identity and the three-firm example. | The covariance criterion in Proposition 2, its sharp bound and the interpretation of allowed links. |
| Theorem 3 and the audit cost | [Scalar17.archive](Proofs/Scalar17Types.lean) combines two sample means and a bias bound. [AuditBridge](Proofs/AuditBridgeTypes.lean) checks the three-mean audit, excess bound and rate comparisons. | Interpretation of the signed residual, moment bounds and admissibility of the rare laws. A zero moment bound gives a constant reading. |
| Section 5.2 | [Release21.mixture and recover](Proofs/Release21Types.lean) check the conditional variance and inversion for two wage groups. | Choice of groups, rounding bounds, crossing certificates and comparison with CFM ranks. |

Section 5.3 uses Gaussian projections and independent chi-square pivots.
The paper gives that argument. Lean checks the grouped reading used there.
The numerical replication checks the empirical calculations and simulation.

### Grouped readings and wage reconstruction

For group totals $S_c$, let $s=\sum_c S_c$ and $t=\sum_c S_c^2$.
`Release21.residual` expands the variance of a uniformly chosen group.
The difference between the squared normalised total and the rescaled
reading is $r(s^2-t)/[n(r-1)]$, so it involves only cross-group products.
For three firms, `links` combines the partitions $12|3$, $1|23$ and
$1|2|3$ with weights $3/2$, $3/2$ and $-2$. Only $2X_1X_3$ remains.

For wage shares $a,b$, the three outputs $a,b,a+b$ have probabilities
$(1-p)/2,(1-p)/2,p$. The `mixture` identity expands their variance.
For $0<p<1$, `recover` gives $(a+b)^2$ from this variance and the one
at $p=0$. The [companion statements](Proofs/Release21Types.lean) spell out
the second moment and mean independently of the definition used in the proof.

### The critical level

Write $q=1-1/B$. At $\alpha=q^h$, Theorem 2 allows uniformly bounded
expected relative length exactly when $j>h$ and $\rho$ is finite, allowing
independent randomisation. The ratio $\rho$ measures variation within a
connected interval of compatible values. Gaps between intervals are excluded.

For the conditional step, suppose $\theta>0$ and $AS<\theta$. Partition the
outcomes given the audited sum $S$ into the favourable event
$\theta/4\le w\le 2U_0\theta$ and its complement. In `Select19.conditional`,
use $s=S/\theta$, $z=M=2U_0$ and set the lower mass bound to $p_*$. The
parameter named `q` in that lemma denotes $p_*$ here. The proof in the paper
uses the spare independent field to justify that bound. The lemma combines
the two groups and needs no atom at an individual reading. The cases
$\theta=0$ and $AS\ge\theta$ are covered directly.

### Treasury units

For two centred yield changes $x,y$, the squared average is $(x+y)^2/4$.
Its mean is $\theta/2$. The [data checks](../tests/treasury_checks.py)
separately test all 994 daily identities, the exact annual numbers and the
printed values against the [Treasury observations](../docs/treasury.md).

## Reading a pass

The check rebuilds the selected sources in an empty directory, compares
their exported types to the companion `Types.lean` declarations by kernel
definitional equality and replays local declarations at trust level zero.
It accepts only `propext`, `Quot.sound` and `Classical.choice` in the axiom
closure. With Lean on PATH, run `python3 checks/negative.py` from this
directory to test rejection of changed types, local axioms, missing proofs
and unsafe declarations. Receipts appear in `.lake/replay-<selection>.log`.
Review the exact assumptions and [statement hashes](checks/statements.sha256)
separately from any change to a proof.
