# Commuting the operands of advance

For end-to-end package commands and the dependency controls, see the
[local edit workflow](workflow.md).

The patch changes `value = value + 1` to `value = 1 + value`. Both
operands are pure. The original precondition and refusal at ten still
give the signed bound for the successful addition. The two proofs use
`Int.add_comm` to put the goal and signed bound in the new operand order.
The transport region checks literal first and receiver field second,
with both machine schedules preserved.

Apply the patches only to separate, initially identical disposable
source roots. Each root must contain the package files at their normal
repository-relative paths. Set `repo` to the original tree and `changed`
and `incompatible` to the two roots.

```sh
patch --batch --fuzz=0 -d "$changed" -p1 < "$repo/verification/deterministic/edit-package/commute.patch"
patch --batch --fuzz=0 -d "$incompatible" -p1 < "$repo/verification/deterministic/edit-package/incompatible.patch"
```

Create A and Both from the changed source root. Keep B byte-identical.
The only changes to A are its header, the native body proof and the
prefix-linked method proof. Both changes its proof of the shifted A
region. Reimport A, ClientStepA, ClientRefuseA, AB, ClientAB, BA and
ClientBA. Revalidate selections, shifted regions, lifetime and
operation links, clients, controls and outcomes against the new inputs.
The public APIs, source client, two-owner lifetime declarations, B
body, its tickets and the open consumer script are unchanged. Identical
client source does not justify reusing old links or executable objects.

The selected RHS member moves from child path `[0,1,0,1,0,0]` at
line 12 column 13 to `[0,1,0,1,1,0]` at line 12 column 17. The old
proof fails first at the stale member position. The edited proof checks
that path is now absent in all three native definitions. Its replacement
and the equality of the local, AB and executable definitions are
checked before the public method and destruction rules are used.
The incompatible patch computes two plus the receiver. It keeps the
same key, signature, new field site and exact caller body, yet an
execution returns eight. That execution refutes unconditional return
of seven on the incompatible program.

## Independent controls

These tests use the installed edited modules in their normal flat
module layout. Set `THESEUS` to the absolute project executable. Put
the pinned Lean binaries on PATH and set LEAN_PATH to the current
package and project modules, including tests.framework.AuditModules.
Use an empty absolute directory `extra` for the controls.

```sh
export LEAN_NUM_THREADS=1
(cd "$repo" && "$THESEUS" import examples/deterministic/accumulation.hpp "$extra/PriorA.lean" --name Pair.priorA --library --declarations --include examples/deterministic --include examples/deterministic/a --write)
(cd "$incompatible" && "$THESEUS" import examples/deterministic/combined.cpp "$extra/BadClientAB.lean" --name Pair.badClientAB --link examples/deterministic/ab/both.hpp --declarations --include examples/deterministic/ab --include examples/deterministic --include examples/deterministic/a --include examples/deterministic/b --write)
export LEAN_PATH="$extra:$LEAN_PATH"
for unit in PriorA BadClientAB; do
  lean -j1 -R "$extra" -o "$extra/$unit.olean" "$extra/$unit.lean" || exit 1
done
for unit in Reselect Reject EditAudit; do
  lean -j1 -R "$repo/tests/framework/edited" -o "$extra/$unit.olean" "$repo/tests/framework/edited/$unit.lean" || exit 1
done
leanchecker -v Accumulator AccumulatorMethods AdvanceRegion Reselect Reject EditAudit
```

Reselect imports only the edited implementation and current transport
support. Reject adds the earlier and incompatible native inputs.
EditAudit follows transitive kernel dependencies and separates those
controls from the public proofs. This focused check does not measure
work avoided or stand in for the complete package installation gate.
