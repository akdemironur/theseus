# Extracting and returning resources

Import [Theseus.Framework.SpatialPlan](../../Theseus/Framework/SpatialPlan.lean).
The existing `cpp_spatial` and `cpp_store_int` commands keep their behavior.
The following example assumes the Iris notation and the same variables as
the [focused proofs](../../tests/framework/SpatialPlan.lean).

```lean
theorem reserveBorrow :
    integer γ a g x ∗ integer γ b g x ⊢
      (∃ p : Addr, integer γ p g x) ∗ integer γ a g x := by
  cpp_ordered
```

The right request fixes the address. Matching the left existential first
could spend the wrong permission. The ordered tactic reserves the rigid
cell and proves the permutation back to the original entailment. A
`Take P Q F` goal also checks the precise remaining assertion `F`. An
entailment must consume the whole frame. `cpp_unpack` opens a pure fact or
existential on the left with the conclusion fixed. The tactic cannot
export the new binder into the outer frame.

Use `cpp_reserve` to retry a leaf choice after a later request fails.
The tests `retryBorrow` and `retryOwner` each have three requests with
two initial matches per request. The ordered strategy fails on both.
The bounded strategy recovers the original metavariables and tries a
different first witness.

## Stores

For an indexed integer assignment expression use
`cpp_reserve_store rhs at lhs [@slice.focus]`, where `rhs` and `lhs` are
proofs of the two evaluation premises. Replace the focus theorem with
`@Unique.asset.borrow` for a separately owned pointee. The ordered
variant is `cpp_ordered_store`. For an imported assignment statement
use `cpp_reserve_write` with a local or subscript designation.

The [local step laws](../../Theseus/Framework/ResourceLaws.lean) expose
the input, validity, writes, exact slots, word, exit and output model.
They lift the actual indexed step through the unused assertions. The
extraction can generate a wand that takes the updated payload. Restoration
removes that token before looking for its argument. A second restoration
can consume a different token at a different model type.
The [retirement controls](../../tests/framework/ResourceLaws.lean)
use a concrete post-pop release and heap agreement to refute reusing
the retired list payload.

## Search and evidence

* List active `cpp_resource` entries with `cpp_resources`. Rules run in
  the forward direction, including the forward half of a bi-entailment.
  Explicit arguments precede registered ones. The planner derives rigid
  output positions and positions recoverable from the input or local
  premises. Ambiguous open side conditions fail. Direct matches can
  still win before any transformation.
* Supply leaves carry origin IDs and current paths. The index orders exact
  matches, the head with its first two arguments, head alone, then all
  remaining leaves. Unification is authoritative. A bucket grants no
  disjointness, persistence, alias or cast fact. Requests with known inputs
  precede flexible ones. Among direct matches the smallest positive count
  wins, with ties resolved in source order. A missing direct hit may still
  have a rule. The ordering does not compute the number of all possible
  transformed proofs.
* Limits are depth 32, eight nested transformations and 256 attempts.
  `set_option theseus.spatialAttempts 5 in` lowers the global budget.
  A store shares one attempt count across extraction and restoration.
  A rule costs one transformation. The attempt count includes unsuccessful
  alternatives and excludes the preliminary index and feasibility scan.
  This counter is distinct from the incremental measurement protocol.
* `set_option theseus.traceSpatial true` prints selected occurrences,
  permutations, rule applications, rejected alternatives, the inferred
  frame and attempt counts. The tactic constructs and checks a `Take`
  proof before assigning the original goal. Only a checked `Persistent`
  instance supports a copy. A failed search leaves the user free to
  prove the original judgment manually.

## Focused reproduction

Run from the project root with the pinned dependencies and CLI available.

```sh
set -eu
export LEAN_NUM_THREADS=1
for mod in Occurrence Inspect ResourceLaws SpatialPlan
do
  src=Theseus/Framework/$mod
  lake env lean -j1 -o ".lake/build/lib/lean/$src.olean" "$src.lean"
  lake env lean -j1 "tests/framework/$mod.lean"
done
out=$(mktemp -d)
python3 -I -B -W error tests/framework_spatial.py "$out/write"
```

The generated check uses the released dynamic subscript edge from
`fuzz/borrowed.py`. It checks freshness, binds the statement at its
actual declaration, runs both the direct and planned proofs, rejects
a duplicate frame at restoration and checks the link and independent
execution witness. The original import and dependency audit runs on
the planned proof. Kernel replay isolates the direct control because
it exports the same names. This is a symbolic open assignment and a
separate linked witness. A whole-client correctness proof, timing
comparison and unseen transfer require their own evidence.
