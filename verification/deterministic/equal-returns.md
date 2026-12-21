# Two equal FIFO responses on one linked path

The existing [C++ source](../../examples/library/parallel.cpp) uses a
capacity-one queue and two workers. On the [oneLog path](../../Theseus/Library/Concurrent/FifoWitness.lean)
the first worker pushes 10 and then pops it. The second worker fails to
pop from the now empty queue, then pushes 20. The machine terminates
with queue size one. All four operations commit. The two successful
pushes have equal answers and equal saved outputs.

| Worker and sequence | Operation | Old cell | Reply | Saved cell |
| --- | --- | ---: | --- | ---: |
| false, 0 | push 10 | 123 | pushed true | 123 |
| false, 1 | pop | 123 | popped true 10 | 10 |
| true, 0 | pop | 123 | popped false 123 | 123 |
| true, 1 | push 20 | 123 | pushed true | 123 |

[ProtocolReturns](../../Theseus/Framework/ProtocolReturns.lean) proves
that a closed entry remains closed under every legal extension, with
its operation, original output, answer and saved value intact. Therefore
a second return in the same trace has a different worker or sequence
number. The first worker's **current** output in the example is 10.

[ProtocolEqual](../../tests/framework/protocol/ProtocolEqual.lean) derives
the key distinction for any matching scheduler path from the universal
queue plan. [ProtocolEqualLink](../../tests/framework/protocol/ProtocolEqualLink.lean)
uses the existing checked path to exhibit equal replies. It retains the
failed pop, six charged slots and four commitments. Changing only the
last key to the first push's key rules out every proposed final state
and event list, even though the answer matches. This checks equality
of wrapper replies. The two inserted integers differ. The earlier
abstract equal-input example has its own distinct scope.

## Focused check

Use the [protocol prerequisites](protocol.md), with the flat protocol
objects and the audit helpers on `LEAN_PATH`. Let `objects` be their
root and `d` a new absolute external path.

```sh
set -eu
mkdir "$d"
export LEAN_NUM_THREADS=1 LEAN_PATH="$d:$objects"
f=Theseus/Framework/ProtocolReturns
lake env lean -j1 -R . -o ".lake/build/lib/lean/$f.olean" "$f.lean"
src=tests/framework/protocol
for m in ProtocolEqual ProtocolEqualLink ProtocolEqualAudit
do
  lake env lean -j1 -R "$src" -o "$d/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.ProtocolReturns ProtocolEqual ProtocolEqualLink ProtocolEqualAudit
```

Expect six named assumption reports and four module acknowledgements.
The [dependency audit](../../tests/framework/protocol/ProtocolEqualAudit.lean)
excludes concrete executions from the universal proof and the wrong-key
control. The existence proof requires the precise machine witness, the
linked plan and the original path accounting.
