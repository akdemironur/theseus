# Disjoint assembly of the accumulator and owner headers

[Blocks.checked](../../../tests/framework/assembly/Blocks.lean) compares
the independent A and B programs with the two native header aggregates.
It checks every function body, parameter, local, record and field. The
same public caller reaches 7 under either order with 19 slots. The exact
trace enters the destructor of receiver 11 and then source 6.

| Source | Functions | Records | Field, parameter and local ids | AB slots for functions | BA slots for functions |
|---|---:|---:|---:|---|---|
| A | 14 | 3 | 32 | 0 through 13 | 5 through 18 |
| B | 5 | 1 | 5 | 14 through 18 | 0 through 4 |

Both headers use `d1` for their first field. In AB the field from B
becomes `d33`. In BA the field from A becomes `d6`. The [map](../../../Theseus/Framework/Assembly.lean)
aligns the source declaration order with a window of the native target.
It accepts a proposed mapping only after the following checks.

* [Scope](../../../Theseus/Framework/AssemblyScope.lean) tracks the
  declarations visible at each reference in the admitted syntax.
  Sequences extend the environment, blocks restore it, and branches
  and iterations must return to the same environment. A field initializer
  refers to an existing field. Receiver parameters are local to the
  function slot. Ordinary declarations must have unique nonempty ids
  distinct from `this`. The checker validates direct call keys, actual
  argument types and the constructor and destructor receiver. It does
  not reconstruct Clang's overload resolution or prove memory safety.
* `Joined` checks equality of the ordered native rows after the proposed
  renaming, including reference flags, types, implicit casts, calls,
  bodies, source coordinates and cleanup. `slot_injective` separates
  slots belonging to different headers. `Joined.injective` proves that
  the package-qualified name map is injective. `coverage` and the
  two finite coverage proofs give a preimage for all 37 target ids.
  The two images share no declarations. This fragment excludes modules,
  virtual dispatch, constant functions and aggregate tails.
* [Origin](../../../tests/framework/assembly/Origin.lean) checks the two
  exact metadata concatenations, file and ABI separation, and the
  correspondence in both directions between defined function keys and
  the callable header rows after excluding the two deleted operations.
  The copy constructor and assignment still have no machine definition,
  including in both clients. The header programs contain no `main`.
  In each executable `main` is the sole extra function at position 19.
  Source labels and the importer retain their ordinary trust boundary.
* `Joined.embeddings` derives positions and ordered lookups for **every**
  function and record. `Embeds.method` uses these facts to construct
  the earlier one-field transport premises. The proof still supplies
  the source method and local compatibility with the state action.
  [Installation](../../../tests/framework/assembly/BlocksInstall.lean)
  uses `Header.Linked` to reach each executable and applies the
  [transport theorem](transport.md) to the unchanged local proofs.
  [Results](../../../tests/framework/assembly/BlocksResults.lean) add
  the independent witnesses. The [audit](../../../tests/framework/assembly/BlocksAudit.lean)
  compares 15 boundary types by kernel conversion, checks proof bodies
  and forbids the old specialized map proofs and completed clients.
  This first installation transports two methods. The extension below
  transports a third. Body correspondence alone gives no simulation
  theorem for the other functions.

## Reading the shifted field

[Getter](../../../tests/framework/assembly/Getter.lean) installs A's
advance and getter together in the unchanged BA client. The local
getter proof takes the existing `Accumulator.get` execution at the
empty continuation. One receiver slot is spent. The call returns the
stored integer, preserves the accumulator and emits no events.

* `enters` checks the field read, cast, return, scope cleanup and
  barrier independently of the execution proof. The identifier pair,
  destination program and continuation are arbitrary.
* `exactGet` reuses the execution with `Transport.method`. The target
  body and program are parameters subject to `Realization`. Neither
  this theorem nor its region proof depends on the BA import.
* `mapped` obtains the checked move from function index 2 to 7 and
  record index 0 to 1. `linked` extends that lookup to the executable.
  `observer` recovers the getter's original target interface by applying
  the inverse relabeling to the caller's supported heap.
* `shiftedSpec` pairs that observer with `Blocks.step` for index 1 to 6.
  [GetterResults](../../../tests/framework/assembly/GetterResults.lean)
  combines the all-choice proof with the independent BA execution.
  The exact word, result 7 and 19-slot client guarantee are unchanged.

[GetterAudit](../../../tests/framework/assembly/GetterAudit.lean)
compares six endpoint types, requires both original A execution proofs
and excludes the direct target observer and earlier BA client proofs.
Replacing just the getter body by the version reading the old field
leaves the record table, slot and signature intact. The shifted lookup
fails at that field. This control makes no claim about C++ acceptance
of the mutated internal data.

## Distinguishing controls

[Removing the deletion or swapping unsigned pointer arguments](../../../tests/framework/assembly/BlocksControls.lean)
leaves the programs lexically closed with the identical id inventory.
Both fail the body check. Using both unshifted name maps collides at
`d1`. [Scope controls](../../../tests/framework/assembly/ScopeControls.lean)
use the actual reset body to distinguish its live parameter from the
retired temporary. Other checks remove a specialization, direct call,
constructor or destructor target. [Metadata controls](../../../tests/framework/assembly/OriginAudit.lean)
swap table order, collide paths, duplicate a deleted row and introduce
a false definition. All mutations are Lean data.

## Focused reproduction

Start with the [verified Both package output](../packages/README.md)
at `build` and the same compiler and project dependencies. Use a new
absolute `out`. In Bash at the project root, compile the two library
modules and the public tests. Keep witness imports out of the installation.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
mkdir "$out"
for m in AssemblyScope Assembly; do
  lake env lean -j1 -o ".lake/build/lib/lean/Theseus/Framework/$m.olean" "Theseus/Framework/$m.lean"
done
src=tests/framework/assembly
export LEAN_PATH="$out:$build/native:$build/proofs"
for m in ScopePair ScopeControls Origin OriginAudit Blocks BlocksControls BlocksInstall Getter; do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
export LEAN_PATH="$LEAN_PATH:$build/witness"
for m in BlocksResults BlocksAudit GetterResults GetterAudit; do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.AssemblyScope ScopePair ScopeControls
lake env leanchecker -v Origin OriginAudit
lake env leanchecker -v Theseus.Framework.Assembly Blocks BlocksInstall BlocksControls BlocksResults BlocksAudit
lake env leanchecker -v Getter GetterResults GetterAudit
```

The three development groups used separate output directories, the
same installed dependencies and 11 named replay acknowledgements.
All 50 named assumption reports stayed within the project allowlist.
The [source meter](../../../scripts/framework_measure.py) counts 5,067
tokens for the two library files, 3,398 for ScopePair, Origin, Blocks,
BlocksInstall and BlocksResults and 3,585 for controls and audits.
The total of 12,050 excludes the existing local proofs, native inputs
and prior transport rules. The specialized [Shift](../../../tests/framework/Shift.lean)
and [LinkedShift](../../../tests/framework/LinkedShift.lean) files contain
1,950 tokens and check a narrower set of declarations. These counts
describe the additional coverage and cannot establish a saving.

The getter extension adds 1,559 proof and binding tokens, 124 for
the result bridges and 1,160 for controls and audit. Its three module
elaborations took 1.82, 0.72 and 4.84 seconds with existing imports.
The three named kernel checks took 4.24 seconds together. The 13
assumption reports use only the three standard axioms. The earlier
route prices above exclude this separate extension.
