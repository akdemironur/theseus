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

## Checked checksum arithmetic

[The certificate](../../tests/framework/pure/ChecksumCertificate.lean)
selects the loop at statement index 3 in the imported `reverse_checksum`
declaration. It checks the two integer updates, starting with counter
`x` and sum `y`. The second update reads the incremented counter.
The earlier pointer steps stay outside this judgment.

For iteration `k < 65535`, the recurrence gives `x = k` and
`2*y = k*(k+1)`. The auxiliary product `z = k*(k+1)` is mathematical.
Lean separately proves `0 ≤ z ≤ 65534*65535`. The source never computes
that product. Six rows describe lower and upper bounds on `x` and `z`
and both directions of `2*y = z`. Four linear certificates provide the
signed bounds for `x+1` and `y+(x+1)`. Only the checked output rows
remain available for the concluding arithmetic conversion.

[The comparison](../../tests/framework/pure/ChecksumAudit.lean)
requires the full execution type, from live slots and invariant to
memory effect and successor. It compares the certificate with the
[dispatcher](../../tests/framework/pure/DispatchChecksum.lean) and
[recurrence](../../tests/framework/synthesis/RecurrenceCases.lean)
proofs after putting two independent binders in the same order.
The three routes share arithmetic semantics and the operation rule.
The import checks and proof dependency checks enforce independence
between the three execution proofs.

[Six countermodels](../../tests/framework/pure/ChecksumControls.lean)
show that removing any one premise makes a corresponding row impossible
to derive from those left, for every candidate linear trace. They
concern implication between rows. At the actual recurrence state after
65,535 steps, the sum still fits. The next sum would be 2,147,516,416.
The Lean integer operation reports signed overflow. Another control
rejects a trace calculated with the old counter.

Inspect the 17-module graph from the repository root with
`python3 -IB verification/deterministic/development/phases.py details 7 checksum-linear`.
The matching `run 7 checksum-linear` command takes a new external output
directory. The [registered job](development/phases.md) includes syntax
readback, the three implementations, controls and comparison. This is a
separate comparison and leaves the dispatch leaf inventory above intact.
