# Lean checks for random field totals

A resampling variance can bound a squared total without determining it. The
paper studies how this difference changes the number of records that need an
audit. These Lean files check individual mathematical steps. The statistical
claims also rely on the written arguments and the assumptions listed below.

## Run the checks

From the repository root, choose the scope of the run.

| Command | Selection |
|---|---|
| `bash verification/check.sh Finance19` | Three identities for the two-site releases and the Treasury example |
| `bash verification/check.sh Select19` | Four inequalities in `Boundary18` and the conditional coverage calculation |
| `bash verification/check.sh core` | Default [entry modules](checks/core.txt) and their imports, 177 comparisons |
| `bash verification/check.sh all` | Complete [inventory](checks/targets.tsv), 221 comparisons across 47 proof modules |

Replace the selection with any module name in the first column of the
inventory to check just its dependencies and that module. The numbers count
statement comparisons, including intermediate lemmas. They do not count
statistical theorems.

Use **Actions → Lean proofs → Run workflow** to choose `core` or `all` on
GitHub. The core selection includes both Treasury and critical-level checks.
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
| Theorem 1 | [Audit17](Proofs/Audit17Types.lean) checks the inclusion bound and divergence at equality. [Endpoint17](Proofs/Endpoint17Types.lean) controls the chance of an infinite upper endpoint on the signed family. | Choice of the signed ray and coverage on that family. |
| Theorem 2, strict levels | [Release17](Proofs/Release17Types.lean) checks the lower bound from equal readings. [FullRate](Proofs/FullRateTypes.lean) treats the rare-event lower rate when all totals can be recovered. [Joint17](Proofs/Joint17Types.lean) covers the ambiguous case. | Construction of the equal-reading pair and honesty on the alternative laws. |
| Theorem 2, equality | [Boundary18](Proofs/Boundary18Types.lean) checks inclusion, truncation, success and cost inequalities. [Select19](Proofs/Select19Types.lean) bounds the conditional miss probability over a finite partition. | Compactness, the bound on the number of components, measurable endpoints, the independent spare reading and the logarithmic integration. |
| Theorem 3 and the audit cost | [Scalar17.archive](Proofs/Scalar17Types.lean) combines two sample means and a bias bound. [AuditBridge](Proofs/AuditBridgeTypes.lean) checks the three-mean audit, excess bound and rate comparisons. | The square-window identities, signed residual, moment bounds and admissibility of the rare laws. A zero moment bound gives a constant reading. |
| Section 5.2 | [WageBridge](Proofs/WageBridgeTypes.lean) checks weighted rounding errors, quantile crossings and the two exact window formulas. | Data construction, CFM evaluation grid and comparison with published ranks. |
| Section 5.3 | [Simultaneous](Proofs/SimultaneousTypes.lean) checks the paired cutoff and simultaneous coverage, including constant readings. | Gaussian rotation, independence of disjoint pairs, known-scale tail bound and validity of the drift allowance. |

The retained [ArchiveChoice](Proofs/ArchiveChoiceTypes.lean) and
[Cells17](Proofs/Cells17Types.lean) comparisons support the additional
[transfer-rate experiments](../docs/rates.md). They address scale choice
and lower-bound inequalities beyond the fixed-scale result in Theorem 3.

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
