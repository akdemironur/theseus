# Joint slot and ownership derivation

The [focused commands](../../tests/framework/partial/README.md) check
the engine and all three development applications. They include the
generated header import, typed controls and kernel replay. These checks
give no comparative timing, independent audit or transfer credit.

[JointLoop](../../Theseus/Framework/JointLoop.lean) handles a silent
while loop selected from an imported definition. The guard can spend
private slots. It must leave the public store unchanged and return to
the same padded activation for every allowed order. A true body drops
one element and may change the public representation. An empty suffix
always stops. A false test on a nonempty suffix is equally valid.

## What each local proof supplies

* The provider chooses the mathematical invariant and answer, public
  support, owned Iris assertion, and a cursor that identifies both the
  public memory and its active call frame. One layout proof relates
  their old blocks and fixes the frame width. Expired slots remain in
  the array.
* The local decision gives either the final test charge or both
  primitive charges and the next cursor. The guard and body proofs
  must reach those actual stores under the Theseus all-choice semantics.
  The provider proves invariant and support preservation, mathematical
  answer stability, and a local representation update. A destructive
  update must also identify the released blocks, preserve previous
  tombstones, and keep surviving blocks including their generations.
* A selected loop, ordinary continuation, initial validity, support and
  room are required. Entry and return are separate concrete segments.
  Their words are concatenated around the silent loop. A throwing guard,
  divergent endpoints and a continuation with special destructor
  dispatch need a stronger rule.

## What the joint proof derives

`Model.cost` recurses structurally over the input suffix.
`Model.Laws.advance` uses one `Move` to derive the slot balance and
typed transfer for every admitted `Plan.Advanced`. `Charge` and
`Ownership` have the same indices for both cursors and all three
memories. `Model.Laws.stop` derives terminal payment for every false
`Plan.Seen`, including positive rank.

`Model.Laws.atTest` strengthens the invariant of the existing
`While.account` with a prefix of concrete identities and a composed
indexed update. It derives a single final guard, charge and execution
path. `Model.Laws.cleanup` projects retirement, unchanged survivors
and the bound into the final padded public store. A representation
update is threaded through public stores because the activation can
contain mutable temporary cells outside the caller's issued inventory.
`Model.Laws.rule` uses the actual return segment to reach this store
before applying `Indexed.Rule.lift`, retaining arbitrary caller resources
and history. `Model.Laws.traversal` projects the loop-only VC.

## Checked applications

[JointLoop tests](../../tests/framework/JointLoop.lean) specialize
this construction to the imported object-mode int4 search. They use
`Operations.inspect`, `increment`, source entry and return primitives,
and the actual dictionary. They separately compare the recurrence with
`Search.tests`. The derivation does not use the existing whole traversal
as a premise.

| Source | Judgment | What distinguishes it |
|---|---|---|
| Object search | `JointSearch.invoke` | Empty costs two, a hit three and a miss four plus the tail. The borrowed support is restored. |
| [IntList](../../tests/framework/JointDrain.lean) | `traversal`, `clear` | The loop works during life and destruction under an ordinary continuation. The public call consumes the exact list and leaves tombstones for each node and its members. |
| [Partial drain](../../tests/framework/partial/Check.lean) | `drainUntil` | A nested guard spends one even on a surviving suffix. The released prefix and intact tail are projected from the same indexed history. |

The [concrete witnesses](../../tests/framework/partial/Witness.lean)
start at invocation. The key and an unrelated generation-two cell are
issued from the initial store. The [controls](../../tests/framework/partial/Controls.lean)
cross the charge and ownership of distinct real advances with the same
increment. The cursor and memory indices rule out the mixture. Further
controls distinguish wrong payment, stale generation, lost survivor
and inaccessible key.

The existing `While.account` proof supplies execution and descent.
The new part is the structural construction of a joint charge and
indexed update for each transition and the composition of that update
through the final test. The ordinary continuation restriction leaves
the original special destructor continuation on its existing proof.
Full consumer links, independent passes, ablations, audit and matched
measurements are additional obligations.
