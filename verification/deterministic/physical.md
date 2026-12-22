# Inferring projections from local loop effects

[Physical](../../Theseus/Framework/Physical.lean) uses finite rows on
the input state. A row describes the guard and optionally the continuing
body with a successor key. Search compares the entire rows. Duplicate
identical rows agree. Missing rows, differing effects, a different successor
key and an advance on an empty suffix yield no decision.

The caller supplies the model, the local laws of [JointLoop](joint.md),
the edit descriptions and proofs relating them to actual stores.
A read requires an initialized live slot with the stated generation.
A store needs the slot and its typed new value. Release requires a present
block. Spending appends tombstones. These inputs yield the following facts.

| Projection | Proof | Scope |
| --- | --- | --- |
| Slot balance, last charge and guard flag | `Matches.cost`, `Checked.stop`, `Checked.advance` | The recursion decreases on the unprocessed list. A stop includes the final test even at positive rank. |
| Block and cell frame | `Edits.frame` and `Frame.kept` | The block test excludes every touched block. The cell test permits a different index in the same block. Release prevents either kind of reuse. |
| Read and write support | `Edits.support` | Selected live boundary reads and net writes. Internal transient reads are outside this summary. |
| Local slots | `keep` and `rebuild` on `shell` | A search advance preserves three of four local blocks and updates the first cursor field. Drain preserves its receiver local. |
| Complete activation | `Checked.walk`, `Summary.protect` | Precomputed edits, actual final test, slot count, prefix ownership and suffix identities refer to the same endpoint. |

[PhysicalWalk](../../Theseus/Framework/PhysicalWalk.lean) evaluates
`Table.script` from the initial cursor without an execution witness.
Its correctness proof threads a prefix through `While.account`.
A continuing step composes the checked guard and body edits with any
checked suffix. A false test contributes just its guard. The resulting
`Summary` includes the physical edit relation, exact slot bill and script
equality. The indexed adapter uses actual entry and return segments,
preserving the continuation, frame and concatenated word.

## Applications and controls

[PhysicalCalls](../../tests/framework/PhysicalCalls.lean) uses this
adapter for the object-mode four-element search invocation, the
ordinary IntList clear contract and the new partial drain invocation.
The clear local proofs also cover a receiver in destruction. The
nonordinary destructor continuation remains on its direct proof.
[PhysicalPrefix](../../tests/framework/PhysicalPrefix.lean) derives
the partial drain's exact write and release lists by induction without
the original cost function. The returned unrelated cell is preserved
through this inferred list. In the three-node example, the partial
call releases blocks 5 through 10, writes the head twice, spends five
loop slots including the final guard and returns with six spent slots
including the receiver local. The full and empty calls spend eight
and two respectively. These are open call fixtures.

[PhysicalControls](../../tests/framework/PhysicalControls.lean)
checks conflicting rows, same-cost different successors, an unpaid
guard, generation, aliasing and the two shell partitions.
[PhysicalAudit](../../tests/framework/PhysicalAudit.lean) requires the
new physical induction in each public call and excludes the original
completed judgments. The selected sites still need manual local effects,
an invariant, support and answer laws, initialization and exit proofs.
The adapter code and its registrations count as authored input.

[Partial deletion with numeric inference](owned-progress.md) uses the same
edit rows with local test and move bounds. A separate script induction
projects writes and releases without computing the remaining cost.

## Focused reproduction

Use the `objects` directory from the
[partial traversal](../../tests/framework/partial/README.md) and its
pinned project dependencies.

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_PATH="$objects"
for m in Physical PhysicalWalk
do
  f=Theseus/Framework/$m
  lake env lean -j1 -R . -o ".lake/build/lib/lean/$f.olean" "$f.lean"
done
set -- KernelDeps PhysicalSearch PhysicalDrain PhysicalPartial PhysicalControls \
  PhysicalCalls PhysicalPrefix PhysicalAudit
for m in "$@"
do
  f=tests/framework/$m
  lake env lean -j1 -R . -o "$objects/$f.olean" "$f.lean"
done
lake env leanchecker -v Theseus.Framework.Physical Theseus.Framework.PhysicalWalk \
  tests.framework.PhysicalSearch tests.framework.PhysicalDrain \
  tests.framework.PhysicalPartial tests.framework.PhysicalControls \
  tests.framework.PhysicalCalls tests.framework.PhysicalPrefix tests.framework.PhysicalAudit
```

The development checks covered eight transitive dependency conditions
and 45 named reports. The module checker acknowledged nine modules
in 8.40 s on one thread. The [separate passes](separate.md) remain
available for comparison. These checks do not establish a timing win.
