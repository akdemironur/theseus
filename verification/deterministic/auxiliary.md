# Bounded list helper discovery

The opt-in `cpp_aux` tactic first tries the fixed public equations in
`Theseus/Framework/Auxiliary.lean`. It can expose a sufficient inner
equality under congruence. The recursive list argument, changing
accumulator and repeated parameters come from the typed terms and the
constructor equation. Search generalizes candidate parameters, tries
append orientations and constructs one structural list induction per
proposal. The induction hypothesis is available only on the tail.
Specialization must type-check against the original goal with no open
variables. The available public library is unchanged.

## What the examples found

* `cpp_aux_lookup` solves the reverse-of-cons case with
  `List.reverse_cons`. This is library reuse.
* In `AuxiliaryCases.generated` lookup alone fails on an equality of
  two ticket assertions. Congruence exposes the ordered batch equality.
  Proposal 3 derives the stronger equation
  `relink shape b ys xs = shape.rows xs.reverse b ++ ys`
  for every input, endpoint and accumulated batch. Four alternatives
  fail. A second successful proposal, 5, is unused.
* `AuxiliaryReverse` applies the result across the concrete link
  updates, the imported reversal path and the existing caller returning
  42. `AuxiliaryChecksum` uses `cpp_aux_replay 3` at a different,
  arbitrary middle address. Its caller obtains the two portions of
  the output chain from the full checksum invocation. Base, step,
  footprint, split, endpoint exclusion and reassembly are checked.
  A shared child is impossible. The generated proof remains local to
  these applications.

The defaults are 24 proposals, 64 rewrites per branch, depth 5 and
a search ceiling of two million Lean heartbeat units subject to the
enclosing limit. Replaying a recipe checks its terms and the current
goal. Cycles, unsupported forms and exhausted budgets cannot establish
a proposition. `AuxiliaryControls` checks stale endpoints, sibling
substitution, incorrect order and explicit fallback. The handwritten
comparison proof is downstream and excluded from both clients.

## Focused reproduction

Use the [recurrence](recurrence.md), [invariant](invariant.md) and
[chain](views.md) module paths, including `Chain` and `InvariantList`.
Compile `Theseus.Framework.Auxiliary` and `AuxiliaryMode` under the
project root. Make `tests.framework.AuditParts` available. Compile
`AuxiliaryCases AuxiliaryReverse AuxiliaryChecksum AuxiliaryControls
AuxiliaryAudit` with `tests/framework/synthesis` as the `-R` root,
`lake env lean -j1` and outputs on `LEAN_PATH`. Pass these seven
module names to `lake env leanchecker -v`. Discovery, reuse and
discarded attempts are logged independently of the proof audit.
The grammar covers recursive list accumulator equations. Broader
development comparisons remain open.

## A binary helper with two uses

The [tree loop](../../tests/framework/tree/tree.hpp) keeps a stack in a
scratch prefix and a table of pairs in the suffix of one allocation. It
pushes left before right. The stack therefore visits the right subtree
first, even though the table stores the left subtree first. Empty tasks
still take a loop iteration. They never read a table pair.

The [binary tactic](../../Theseus/Framework/AuxiliaryBinary.lean) starts
with the same public rules. For a remaining equality it can descend
through congruent arguments. It considers a closed, unindexed inductive
type with a nullary constructor followed by a binary one. The exposed
recursive equation needs calls on both distinct children. A repeated
composite list argument must occur next to the same call with that
argument emptied, on the append side of the equality. The tactic
generalizes that argument, then progressively more parameters, prioritizing
ones changed by the recursive calls. Recursive hypotheses are specialized
at immediate children. The search uses up to 24 proposals, 64 rewrites per
branch, depth five and the earlier heartbeat ceiling. It checks the resulting
term at the original equality. No application gets registered as a rule.

For [concat](../../tests/framework/synthesis/AuxiliaryTree.lean) both
lookup and the earlier list tactic fail. Proposal 0 retains the starting
offset. The two calls need offsets `k + 2` and `k + 2 + 2*l.count`, so
the induction hypotheses fail to match. Proposal 1 proves

~~~lean
∀ (s : Shape) (k : Nat) (tail : List Task),
  emitVisits s k tail = emitVisits s k [] ++ tail
~~~

It uses seven rewrites in the fork case, including two applications of
the right hypothesis and one of the left. The logged constructor separates
the branches. Specializing the continuation to the second visit schedule
gives the requested equality. The search exhausted this grammar with
one success, using 212,582 raw heartbeats in one observation.
[Controls](../../tests/framework/synthesis/AuxiliaryTreeControls.lean)
include a manual induction at the same type, failed replay of 0 and 2,
a one-candidate cap, a three-rewrite cap, and explicit replay of 1 under
list length (116,311 raw heartbeats). Reversing the order fails on empty
tasks at offsets 0 and 1. Reusing one child twice lies outside this grammar
even when the equation is true. A separate inductive type with a stable
tag admits a larger unused generalization. Reverse of cons reuses
`List.reverse_cons`.

* **Termination.** The programmer defines an agenda of pending visits.
  One edge removes its head by `concat`, so the length decreases.
  [The first proof](../../tests/framework/synthesis/AuxiliaryTreeRun.lean)
  supplies this metric to `TreeBody.implementWith`. The open caller yields
  three. Adequacy excludes stuck states and other outcomes.
* **Table coverage.** [A second proof](../../tests/framework/synthesis/AuxiliaryTreeCells.lean)
  applies the exact same theorem directly in two places. One gives the
  permutation of the `2*n` physical indices. The other fixes their order
  for every complete sequence of the original pending-forest edges. Trail
  existence uses the earlier `Tree.rank` with the visit and skip laws.
  [Two indexed accesses](../../tests/framework/synthesis/AuxiliaryTreeRead.lean)
  select the actual loads at lines 15 and 17. The second uses the updated
  arena after the first push. [The step](../../tests/framework/synthesis/AuxiliaryTreeStep.lean)
  consumes both reads and returns a `Loaded` witness. [The loop](../../tests/framework/synthesis/AuxiliaryTreeSweep.lean)
  assembles them into `Reads` and recovers the final count from the length.
  Its proof of the same public specification bypasses the agenda, the first
  metric, the old loop implementations and the first client proof. Both
  routes share selection, storage laws, tree representation and open caller.
  The indices are a proof projection of those two source loads. Scratch
  accesses and a machine event log fall outside the projection.

For the [three-node caller](../../tests/framework/synthesis/AuxiliaryTreeCheck.lean)
the projected order is `4 5 8 9 6 7`. Duplicating `8 9` preserves length
and values. Swapping the two sibling pairs preserves coverage. Both fail,
as does a table access on the empty tree. The [metric audit](../../tests/framework/synthesis/AuxiliaryTreeAudit.lean)
checks seven type comparisons, the structural induction and direct
instantiations. [The second audit](../../tests/framework/synthesis/AuxiliaryTreeCellsAudit.lean)
checks both direct uses and closure exclusions. Forbidding `Loaded.length`
in the second client failed at that dependency in a separate mutation.

| New sources | Lines | Active | Tokens |
|---|---:|---:|---:|
| Binary search for a helper | 249 | 229 | 2,878 |
| Schedule, metric and first client | 88 | 70 | 636 |
| Coverage, accesses, step and sweep | 386 | 329 | 4,236 |
| Controls, both audits and second client | 272 | 236 | 3,560 |

These are whole-file [source charges](scalar-cost/discovery.py) using
`charge`. The declaration of `concat` including two failure checks takes
5 lines and 54 tokens versus 9 and 125 for `manual`. That difference
cannot cover the new engine cost. The schedule, layout, model facts,
proofs using the equality and client scripts remain authored. Both uses
are public development work on one program. The theorem stays local.

### Inspect and reproduce

With the [development prerequisites](development/phases.md), select a new
external path for `out`. The plan contains 27 modules including both
native inputs. The focused observation checked both translations,
compiled the eleven added modules against existing support and got
five and six exact named kernel acknowledgements in two groups.

~~~sh
dev=verification/deterministic/development
python3 -IB "$dev/phases.py" details 5 auxiliary-binary
python3 -IB "$dev/test_phases.py" Selection.test_binary_helper
python3 -IB "$dev/phases.py" run 5 auxiliary-binary "$out"
python3 -IB "$dev/phases.py" check 5 auxiliary-binary "$out"
~~~
