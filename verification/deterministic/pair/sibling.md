# Reopening a proof after a sibling fixes the binder

The [receipt controls](receipts.md) include a pending entry in the
substitution data. Here the unknown is a live Lean metavariable. In each
edited parent the same existential `Args` hole occurs in a resource
premise, in `world` and in `prior`. The source and policy reads agree for
both possible binders. The parent proves this equality and also proves
that `Plan.Matches` with the first receipt fails at the second binder.

The [test tactic](../../../tests/framework/edits/Sibling.lean) reads the
[exported local proof](../choice/retained.md) as data.

1. Apply the original resource witness. The hole becomes `a` and
   [ProofRecall.applyChecked](../../../Theseus/Framework/ProofRecall.lean)
   accepts the application at `a`. Restore the saved tactic state.
2. Require the same proposal to fail with an unsettled judgment. The
   resource goal and shared hole must remain open.
3. Apply the live witness to the same resource goal. Only this operation
   has permission to assign the synthetic opaque argument. Check both
   typed argument positions for `b` and require the old application to
   fail with different typed inputs.
4. Kernel-check a fresh application of the abstraction to `b` in the plan
   goal's context. Fill that goal and check the independent conjunction
   remains open with its original goal ID, tag, local variable IDs and
   instantiated target. Each parent proves the conjunction separately.

Both parents check the actual ordinal tape and current reads through
`Plan.Checked.exchange`, use the current premise and prove the fresh
resolution equation. The edited branch stays local to the enclosing
theorem. Each result is conditional on admissible arguments.

* [CountEdit.parent](../../../tests/framework/edits/SiblingCount.lean)
  covers one signed raw-pointer iteration, including cursor progression,
  bounds and frame. It reopens the comparison and miss proof and rebuilds
  the hit with addition and assignment. `changedKey` uses element 4 and
  changes the key from 5 to 4.
* [ResetEdit.parent](../../../tests/framework/edits/SiblingReset.lean)
  reopens the null arm with its destructor word and seven slots. The
  replacement captures the old pointer and uses three slots.
  `changedTarget` changes the initial owner from empty to holding block 1,
  then obtains both indexed rules with a replacement at block 4.

The [audit](../../../tests/framework/edits/SiblingAudit.lean) checks the
two inhabited examples and inspects each compiled parent. It requires the
exact decoded abstraction applied to the second binder, rejects another
argument and checks dependencies through both parents and both examples.
It requires the retained primitives, edited branch and validation laws,
and excludes the earlier completed proofs, replaced branch rules and
opposite edit. The audit alone imports `ReuseChecks` for its witnesses.

The [current declaration check](current.md) separately ties substitutions
to actual parameter and local declaration reads, including reference bits.

## Focused reproduction

Keep `LEAN_PATH` from [receipt exchange](receipts.md) with `ReceiptProfiles`,
`ReuseCount`, `ReuseReset`, `ReuseChecks` and their dependencies available.
Include the installed `ProofData` and `ProofRecall` modules. Set `nodes`
to the [export directory](../../../tests/framework/proofdata-export/README.md)
with both DAGs and `d` to a new absolute directory outside the checkout.
Keep the original producer modules off the consumer search path.

```sh
set -eu
mkdir "$d"
mkdir "$d/src" "$d/objects"
cp tests/framework/edits/Sibling*.lean "$d/src/"
for name in count reset; do
  cp "tests/framework/receipts/$name.json" "$nodes/$name.dag.json" "$d/src/"
done
export LEAN_NUM_THREADS=1 LEAN_PATH="$d/objects:$(lake env printenv LEAN_PATH)"
for m in Sibling SiblingCount SiblingReset SiblingAudit; do
  lean -j1 -DElab.async=false -R "$d/src" -o "$d/objects/$m.olean" "$d/src/$m.lean"
done
leanchecker -v Sibling SiblingCount SiblingReset SiblingAudit
```

The focused development check produced both rejection traces, two
confirmed final binders, four axiom reports limited to `propext`,
`Classical.choice` and `Quot.sound`, and four replay acknowledgements.
The negative checks run during elaboration. Replay checks the resulting
declarations. This exercises the [bounded plan](reuse.md) under a trusted
local installation. It supplies no general tactic dependency tracking,
work reduction measurement or release acceptance.
