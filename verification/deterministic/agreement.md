# Agreement of the cost and ownership projections

[JointAgreement](../../Theseus/Framework/JointAgreement.lean) proves a
property of the [joint loop plan](joint.md) for arbitrary local laws.
A fixed cursor determines the input memory, guard result and guard
memory. If two decisions advance from that cursor, constructor
injectivity gives the same next state, suffix and cumulative payment.

* `Charge.agrees` identifies both stores before the body, the entire
  target cursor and the final store of independently certified cost
  and ownership edges. The two proofs need a common source cursor.
  Equality of the increments alone would permit combining consecutive
  deletions incorrectly.
* `Laws.splitAt` decides on the flag of the input cursor. It gives
  either a paid stop with no possible advance or one joint advance with
  no possible false test. In the second case it proves uniqueness for
  **every** admitted `Advanced` witness.
* The theorem concerns the selected plan. The local `Laws` and the
  original execution induction still supply progress, admissible
  operand orders and the operation result. A divergent guard or
  multiple endpoints require another plan.

[JointAudit](../../tests/framework/partial/JointAudit.lean) applies this
to the paid partial deletion. Starting with three nodes, no choices of
the other memories can certify the third cursor as the immediate
successor of the first. After two deletions no further advance is
possible, and the last test costs one. This proof does not invoke the
earlier theorems for the specific wrong endpoint or extra guard.

## Comparing proofs at the open target

For each of the three targets the `Routes` fields check the joint
proof, both independent passes, the two individual ablations and the
physical table induction. The audit checks dependencies one operation
at a time. In particular the hand-computed cost must still use the
automatic resource pass and cannot use the automatic cost pass.
The corresponding condition holds for the handwritten ownership proof.

| Operation | Target | Shared inputs |
| --- | --- | --- |
| int4 object search | `Separate.Scan.Target p` | Linked header, cursor dictionary, input suffix, exact slots and room |
| IntList clear | `Offers p .clear` under the link | List ownership, deletion and exchange, exact live invocation |
| Drain until key | `Separate.Partial.Target` | Actual header, separate key loan, consumed prefix, owned suffix and tombstones |

The joint and table routes both consume `continueFrom`, `advance`,
`stop`, prefix advancement and cleanup. Only the first uses the
original `Laws.atTest` and `Laws.rule`. The table route requires
`Physical.Checked.walk` and its own rule. Each operation excludes
completed proofs from the other routes and concrete witnesses.
The [separate derivations](separate.md) share local effects and the
final adapter. The older manual traversal fixtures have a narrower
scope than the open targets.

## Focused check

Use the [partial](../../tests/framework/partial/README.md),
[separate](separate.md) and [physical](physical.md) prerequisites
in a single `objects` directory. The additional check is

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_PATH="$objects"
f=Theseus/Framework/JointAgreement
lake env lean -j1 -R . -o ".lake/build/lib/lean/$f.olean" "$f.lean"
for f in tests/framework/AuditModules tests/framework/AuditParts tests/framework/partial/JointAudit
do
  lake env lean -j1 -R . -o "$objects/$f.olean" "$f.lean"
done
lake env leanchecker -v Theseus.Framework.JointAgreement tests.framework.partial.JointAudit
```

The audit follows the actual payloads of 20 imported modules. The
observed 12 duplicate equation proofs had the same names and types.
The check follows the dependencies of both copies. The two module
acknowledgements refer to the added modules only. The 15 named reports
used only the original three allowed assumptions. This is a dependency
and statement comparison. It does not measure the relative performance
of the five constructions.
