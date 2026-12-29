# Lean verification of the spatial bootstrap results

The paper asks when a bound on a squared total is enough for inference. The most
delicate distinction is between the number of fields that **bound** the audited
sum and the number that **determine** it. This directory checks the parts of
the argument where losing that distinction, conditioning on the wrong event
or choosing a scale after seeing the law would change the conclusion.

## Run one check

From the repository root, run

```sh
bash verification/check.sh Release17
```

This checks the strict lower bound for relative interval length. Lean follows
the local imports automatically. To check a different conclusion, replace
`Release17` with the module name at the start of any row below.

| Module and exact statement | What the proof establishes | What the reader supplies |
| --- | --- | --- |
| [GapBridge](Proofs/GapBridgeTypes.lean) · Proposition 1 | Equality of quadratic observation laws identifies the target precisely under the span condition. | The window formula from the random origin. |
| [Audit17](Proofs/Audit17Types.lean) · Theorem 1 | The all-low event yields an inclusion bound even with zero audits. Its integral diverges at equality. | The choice of the signed ray or the fixed two-site reading. |
| [Endpoint17](Proofs/Endpoint17Types.lean) · Theorem 1 | On the signed family the upper endpoint has mass at infinity at least $1-\alpha/q^j$. | Honesty on that family. This bound is zero at equality. |
| [Release17](Proofs/Release17Types.lean) · Theorem 2 | For $\alpha<q^h$, agreement on all windows and the single audited sum forces a lower bound growing with the high value. | A pair with the same readings, as constructed in [Pair17](Proofs/Pair17.lean), and coverage for the alternatives. |
| [FullRate](Proofs/FullRateTypes.lean) · Theorem 2 | When $h=m$, the rare-event lower bound holds for any audit subset. The proof constructs independent signed draws and computes the event probabilities. | Honesty and finite expected length on the one-dimensional family. [Joint17](Proofs/Joint17Types.lean) treats the ambiguous case using switch probabilities. |
| [ArchiveChoice](Proofs/ArchiveChoiceTypes.lean) · Theorem 3 | One scale and one rule, chosen before the law, satisfy the risk, coverage and length bounds including the cap. | Moment and bias bounds on the selected target scores and archive corrections. |
| [Cells17](Proofs/Cells17Types.lean) · Appendix | The scale split, rank penalties and likelihood cost inequalities used in the lower bound. | Membership of the cell laws in the spatial class and the Gaussian identities. |
| [Simultaneous](Proofs/SimultaneousTypes.lean) · Section 5.2 | The paired cutoff and two radii give simultaneous coverage under the signed drift bound, including constant readings. | The Gaussian mixture representation, independence across disjoint pairs, and the known-scale tail bound. Dependence across scales is allowed. |

The files ending in `Types.lean` state exactly what is compared. The proofs
are alongside them, for example [ArchiveChoice.upper](Proofs/ArchiveChoice.lean).
Here $q=1-1/B$. The general boundary $\alpha=q^h$ when $j>h$ remains open.
The paper handles the two-site example separately. The formal checks cover
the stated implications. The full spatial minimax argument, Gaussian
rotation, fixed-dimensional extension and the application of external
results still require the written proofs.

## Run the paper checks

| Command | Selection |
| --- | --- |
| `bash verification/check.sh` | Eight [entry modules](checks/core.txt) and their imports. |
| `bash verification/check.sh all` | Also check spatial geometry, correlation calculations, the relative upper rate and wage reconstruction. |
| `bash verification/check.sh Cells17` | Only the cell inequalities. This is the smallest independent check. |

Use **Actions → Lean proofs → Run workflow** to choose a selection on GitHub.
Pushes to the verification files and pull requests touching them run the core
selection. The job summary lists the matched declarations. It needs no data,
project secrets or write access. In a Codespace, use the same commands in the
terminal. The numerical replication runs separately.

For a local run use Python 3.10+, Git, Bash and [elan](https://github.com/leanprover/elan).
On x86-64 Linux without Lake, the script can install the checksum-pinned Lean
release locally using curl, tar and zstd. The first run needs network access
and several GB of space. The versions are [Lean 4.19.0](lean-toolchain) and
[mathlib at c44e0c8](lake-manifest.json). With dependencies already cached,
run `cd verification` and `lake env python3 checks/verify.py core`.
Set `WORKERS=1` for a smaller machine.

## Reading a pass

The check rebuilds the selected Lean sources in an empty directory. It compares
the exported types to the [expected inventory](checks/targets.tsv) by kernel
definitional equality and replays every local declaration at trust level zero.
The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
An unsafe or partial declaration, a local axiom, a missing proof or a type
mismatch fails the check. With Lean on PATH, run `python3 checks/negative.py`
from this directory to test these safeguards. Detailed local receipts appear
in `.lake/replay-<selection>.log`.

The inventory includes helper results and definition checks. Each comparison
is relative to the definitions and assumptions in the source. When changing a
statement, review its mathematical meaning and the diff in
[statement hashes](checks/statements.sha256) separately from the proof.
The original [numerical revision](https://github.com/TrompetteMarine/spatial-boostrap-replication/tree/8315758649c95208e5583e08ee011ecff72205af)
is unchanged. Section and theorem numbers here refer to manuscript I017.
