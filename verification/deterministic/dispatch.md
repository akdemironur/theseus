# Explicit pure dispatch

After the source and resource steps, `cpp_pure [h₁,h₂]` attempts the
current pure goal using the named local propositions and their typed
data dependencies. An empty list supplies no hypotheses. Unlisted local
proofs, changed arithmetic instances and effectful goals are refused.
The original state is restored on failure. Each candidate proves a
temporary implication. The kernel checks it before specialization and
assignment to the original goal.

`Theseus/Framework/DispatchMode.lean` fixes the type classifier and
the ordered rule lists. At most four routes are attempted. The combined
term budget is 128 nodes with a depth check. Route order is proved
acyclic. Simplification uses at most 64 steps in the arithmetic rules.
The polynomial fallback has bounded branching and no theorem triggers.
The successful trace contains the declaration, kind, sizes and ordered
attempts. It counts a leaf once regardless of failed routes.

## Residual inventory

| Group | Kinds and counts | Total |
|---|---|---:|
| Addressing and memory | projection 2, location 1, array 2, map 2 | 7 |
| Model and footprint | list 1, split 1, permutation 1, region 1 | 4 |
| Index arithmetic | offset 2, arithmetic 2 | 4 |
| Machine widths | conversion 2, signed 7 | 9 |
| Unbounded arithmetic | recurrence 1, integer 6 | 7 |

The ten enclosing declarations log 31 leaves with 41 attempts, all
20 routes represented and a maximum of 117 nodes. By application the
counts are 11 queue, 4 reversal, 4 integral and 12 checksum. The
checksum proof separates the two sign and product bounds. Its
mathematical identities never discharge a runtime fit obligation by
themselves. These development counts exclude explicit bridges and
controls.

The five common judgments in `DispatchAudit` compare the dispatcher
with both existing arms of the [pure experiments](pure.md). They
cover the queue expression sites, reference and projection calls,
pop and the selected reversal iteration. The two integral calls are
complete call proofs. Other results concern local operations. The
13 controls check failure isolation, missing or mismatched inputs,
a changed operator, side effects, bad index, zero capacity, wrong wrap,
signed overflow, missing range, cyclic ordering and excessive size.

Use the output paths for the [recurrence](recurrence.md) source and
the pure arms, with all `tests.framework.pure` objects under the same
module root. Compile `Theseus.Framework.Dispatch` and `DispatchMode`,
then `DispatchSites DispatchIntegral DispatchChecksum DispatchControls
DispatchAudit` under `tests/framework/pure`. Use `lake env lean -j1 -R .`
with module-relative outputs and `lake env leanchecker -v` on the seven
module names. The dependency audit includes the selector implementation
and the proof arm separately. No switch in default or timing claim
follows from these checks.
