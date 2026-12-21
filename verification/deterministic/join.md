# Joining two incoming paths at a typed continuation

`Theseus.Framework.Join.Site` fixes the continuation code including
handlers, stack and exit. Each Boolean tag selects its own payload,
store predicate, resources, exact charge and event word. `Edge.inject`
introduces the existential packet. `bind` applies the tail for every
tag and payload with the actual store, arbitrary prior history, caller
resources and final continuation. The word is appended associatively.

`fork` requires precisely the two legal silent successors and covers
both by the machine rule. `split` is a symbolic case analysis and does
not spend a machine step. These rules handle finite reconvergence.
A different destination requires separate paths. The construction
supplies no loop induction and does not merge executable states.

## Two applications

* `JoinGate` executes the pointer comparison in the owner gate in
  both permitted operand orders. The intermediate stacks differ.
  The comparison consumes the two arguments before the shared
  short-circuit tail can run. Both the skipped and evaluated right
  operands are proved. `GateJoin.verified` gives normal 27 for the
  linked client. The independent witness checks disposal and refutes 3.
* `JoinIterator` composes the public MiniVector reserve and size methods
  with sufficient credits. No-change and publication can share size.
  The saved pointer slot persists on both paths. Only the former retains
  the old borrow. Publication invalidates it and the old allocation is
  dead. `JoinSaved` preserves the actual caller resource. This open
  composition uses the linked header operations. It does not assert an
  adjacent pair of calls in an existing driver.

The direct, named-tail and packet arms have separate dependency checks.
The controls cover an omitted order, a charged skip, a changed word,
a mismatched handler or exit, a stale pointer, a changed index, a lost
alternative and the framed rule. The measurements in the comparison
modules count eligible representatives. Timing and adoption remain open.

## Reproduction

Prepare the public `tests/framework/guarded_move.cpp` as `case.cpp`
with the project toolchain and the included header at its project path.
Generate the fixture with the native importer.

```sh
theseus import case.cpp Program.lean --name Campaign.program \
  --link examples/library/unique_int.hpp --declarations --write
```

Compile `Program` in that fixture directory. Build
`Theseus.Framework.Join` and the three test helpers `KernelDeps`,
`AuditModules` and `AuditParts` under `tests.framework`. With
`tests/framework/plan` as the `-R` root compile the following names
with prefix `Join` and `lake env lean -j1`.

1. `Gate Owner Iterator OwnerLink OwnerWitness IteratorControls Controls`
2. `IteratorCompare OwnerCompare Saved IteratorLink Deps Closure`

Use module-relative outputs on `LEAN_PATH` and pass the resulting
modules to `lake env leanchecker -v`. The imported comparison arms can
independently force the same three `Memory.designate` equation theorems.
`AuditParts` checks matching types, retains both raw proof bodies for
dependency traversal and reports their module origins. It rejects a
collision with a non-theorem or a different signature.
