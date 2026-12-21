# Choices in the retained proof

The two [receipts](../pair/receipts.md) use an ordered list of rules.
[ChoiceTrace](../../../Theseus/Framework/ChoiceTrace.lean) visits a
candidate exactly once per search. On a budget miss it reports no visits
and no winner. Otherwise it records all names, including disabled or
irrelevant rules. A higher priority wins. On a priority tie, a lower cost
wins. The first equal candidate keeps its ordinal.

The proof `result` identifies the winner with `Policy.choose` for any
policy and task. `attempted` proves the complete visit order and `count`
composes the visit count through products. `selected` proves the index
points to that candidate. For any complete resolution, `read` proves
that interpreting the generated prefix against the captured inputs
recovers the entire answer and preserves an arbitrary unused suffix.
`loaded` specializes this fact to an existing checked node.

[ChoiceMode](../../../Theseus/Framework/ChoiceMode.lean) emits the literal
indices and a structured diagnostic. The two public consumers use the
current typed receipt check. No tactic output is an assumption of either
proof. The [audit](../../../tests/framework/choice/ChoiceAudit.lean)
requires `readBack` and excludes resolution and encoding from the two
tape theorems. Rule visits are only one component of the cost. Comparing
a checked tape with the original inputs, scanning a list by index,
looking up sites and proving the obligations still cost work.

## Focused check

Use the [receipt prerequisites](../pair/receipts.md) and the same
`LEAN_PATH`. Let `receipts` contain the flat receipt modules. Let `d`
be a new external directory. Start in the project root with
`Theseus.Framework.ChoiceMode` and its imports built.

```bash
set -eu
mkdir "$d"
export LEAN_NUM_THREADS=1 LEAN_PATH="$d:$receipts:$LEAN_PATH"
src=tests/framework/choice
for m in Choices ChoiceAudit; do
  lake env lean -j1 -R "$src" -o "$d/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.ChoiceTrace Theseus.Framework.ChoiceMode Choices ChoiceAudit
```

The two count searches each visit three candidates and select ordinals
1 and 2. The reset search visits two and selects ordinal 1. Controls
cover tie order, priority, cost, disabling, exhausted budget, a table
without an active rule and a non-closed policy. The four modules have
six engine and ten application axiom reports.
