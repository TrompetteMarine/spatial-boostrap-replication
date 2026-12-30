# Lean checks for random field totals

A resampling variance can bound a squared total without determining it. The
paper studies how this difference changes the number of records that need an
audit. These Lean files check individual mathematical steps. The statistical
claims also rely on the written arguments and the assumptions listed below.

## Run the checks

From the repository root, choose the scope of the run.

| Command | Selection |
|---|---|
| `bash verification/check.sh NetworkShare` | Six checks of the stock-return algebra and rounding decisions |
| `bash verification/check.sh TwoSites` | Three identities for the two-site designs |
| `bash verification/check.sh Groups` | Two identities for group totals and overlapping exposures |
| `bash verification/check.sh Select19` | Boundary inequalities and the conditional coverage calculation |
| `bash verification/check.sh core` | Ten [entry modules](checks/core.txt) and their dependencies |
| `bash verification/check.sh all` | Full [inventory](checks/targets.tsv) of 132 comparisons in 31 modules |

The two profiles currently cover the same modules. A comparison checks one declared statement, which may be an intermediate lemma. Six checks concern the earlier stock application. The current [insurance audit](../insurance/README.md) is verified numerically in Python. Its data and statistical assumptions are outside the Lean checks. Any module named in its first column can be run separately with its dependencies.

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
| Section 2 | [TwoSites](Proofs/TwoSitesTypes.lean) expands the pooled variance, the separate variance and their reconstruction formula. | Uniform subset laws, the common centring sign and attainability of the endpoints. |
| Theorem 1 | [PrecisionBridge.observableUpper](Proofs/PrecisionBridgeTypes.lean) checks the upper limits. [Audit17](Proofs/Audit17Types.lean) checks the inclusion bound and divergence at equality. [Endpoint17](Proofs/Endpoint17Types.lean) controls the chance of an infinite upper endpoint on the signed family. | Construction of an observable upper bound, choice of the signed ray and coverage on that family. |
| Theorem 2, strict levels | [PrecisionBridge](Proofs/PrecisionBridgeTypes.lean) checks coverage and expected length for the upper rate. [Release17](Proofs/Release17Types.lean) checks the lower bound from equal readings. [FullRate](Proofs/FullRateTypes.lean) treats the rare-event lower rate when all totals can be recovered. [Joint17](Proofs/Joint17Types.lean) covers the ambiguous case. | Construction of the equal-reading pair and honesty on the alternative laws. |
| Theorem 2, equality | [Boundary18](Proofs/Boundary18Types.lean) checks inclusion, truncation, success and cost inequalities. [Select19](Proofs/Select19Types.lean) bounds the conditional miss probability over a finite partition. | Compactness, the bound on the number of components, measurable endpoints, the independent spare reading and the logarithmic integration. |
| Grouped readings, example | [Groups.residual and links](Proofs/GroupsTypes.lean) check the group variance identity and the three-firm example. | The covariance criterion in Proposition 2, its sharp bound and the interpretation of allowed links. |
| Theorem 3 and the audit cost | [Scalar17.archive](Proofs/Scalar17Types.lean) combines two sample means and a bias bound. [AuditBridge](Proofs/AuditBridgeTypes.lean) checks the three-mean audit, excess bound and rate comparisons. | Interpretation of the signed residual, moment bounds and admissibility of the rare laws. A zero moment bound gives a constant reading. |
| Earlier stock application | [NetworkShare](Proofs/NetworkShareTypes.lean) checks the contrast identity, the Fieller polynomial, the bound at correlation −1 and two decisions throughout the rounding boxes. | Common bootstrap draws, centring and divisor within each column, source accuracy and the normal approximation. |

### Stock-return rounding

The 1992 and 1997 comparisons use previous month-end weights. For each column, every coefficient and standard error may vary over its rounding interval of half-width 0.005. The two signed tests at 70% then give opposite conclusions with recovered covariance. Both include 70% under zero covariance. The Lean proofs hold even without restricting the sum of the coefficients to the printed total's rounding interval. The [replication code](../reproduce.py) also checks the tighter restriction.

### The critical level

Write $q=1-1/B$. At $\alpha=q^h$, Theorem 2 allows uniformly bounded
expected relative length exactly when $j>h$ and $\rho$ is finite, allowing
independent randomisation. The ratio $\rho$ measures variation within a
connected interval of compatible values. Gaps between intervals are excluded.

For the conditional step, suppose $\theta>0$ and $AS<\theta$. Partition the
outcomes given the audited sum $S$ into the favourable event
$\theta/4\le w\le 2H\theta$ and its complement. In `Select19.conditional`,
use $s=S/\theta$, $z=M=2H$ and set the lower mass bound to $p_*$. The
parameter named `q` in that lemma denotes $p_*$ here. The proof in the paper
uses the spare independent field to justify that bound. The lemma combines
the two groups and needs no atom at an individual reading. The cases
$\theta=0$ and $AS\ge\theta$ are covered directly.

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
