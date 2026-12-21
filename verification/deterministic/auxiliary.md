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
