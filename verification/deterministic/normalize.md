# Local sharing and staged measures

`cpp_count_terms =>` traverses a completed proof and reports eligible
terms. `cpp_share_terms =>` selects an earlier representative only
after exact expression and inferred type equality. Hashes select
buckets. A binder opens with a fresh local and a separate table. No
table survives the pass. Open proof goals, unresolved metavariables,
a changed term, depth above 2048 or a traversal beyond 250000 visits
fail the attempt. The original goal is assigned only after validation.

`NormalizeMeasure` interprets a restricted grammar of natural numbers
from list length, address projections, padded block counts, constants,
sum and multiplication by a literal. `Measure.sound` relates each
normal value to its source. An unchanged projection needs its own
proof. The evaluator supplies no memory read or ownership fact.

## Development counters

| Proof | Direct visits | Shared visits | Shared selections | Staged visits | Staged selections |
|---|---:|---:|---:|---:|---:|
| Borrow bundle | 9093 | 9093 | 376 | 8709 | 304 |
| Search step | 13133 | 13133 | 407 | 7681 | 145 |
| Search including named step reference | 52092 | 52092 | 537 | 52092 | 537 |

Direct mode counts hits and selects zero representatives. Visits count
expanded occurrences in the expression under inspection, with each
named helper measured separately. Staging changes the helper body.
The caller still refers to that helper by name. These counts establish
no elapsed-time, memory or object-size savings. All modes remain opt-in.

## Focused comparison

With existing source imports and `tests.framework.{KernelDeps,AuditModules}`
available, compile `Theseus/Framework/{Normalize,NormalizeMeasure}`
then `tests/framework/plan/Normalize` followed by the suffixes
`Borrow Scan Controls Audit Closure`, each as its own Lean module.
Use `lake env lean -j1 -R .` and module-relative outputs on `LEAN_PATH`,
then `lake env leanchecker -v` on the seven module names.

The three arms cover the same slice judgments and actual int4 traversal.
The audit requires independent direct and shared operations and the
staged soundness theorem in the staged arm. The tactic implementation
cannot appear in the resulting proofs. The controls include deliberate
hash collisions, distinct binders, restored state, a changed index,
changed signedness, unresolved terms and recovery after a tactic leaves
children. The closure check covers both implementation and proof modules.
