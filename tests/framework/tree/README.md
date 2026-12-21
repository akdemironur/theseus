# Public binary tree traversal

`tree.hpp` performs an iterative depth-first traversal. The client in
`tree.cpp` initializes a three-node tree in an automatic array, calls
`visit_tree`, reads the count and releases the array on return.

## Domain and result

For a finite ordered shape with `n` nonempty nodes, reserve `3*n + 1`
initialized integers. This length must fit signed 32-bit `int`. The first
`n + 1` cells form a stack containing just the root offset and zero padding.
The rest is a preorder table of pairs of child offsets. Zero is the empty
child. A nonempty node points only to strictly later rows. The two child
subtrees occupy disjoint intervals. The empty tree uses one stack cell.

The caller lends the entire slice at its current generation and keeps the
allocation owner. The function writes `n` in cell zero, clears the remaining
stack slots and preserves every link and the outside frame. It retires five
private slots for the two parameters and three scalar locals. The caller
supplies room for those slots. It separately owns and retires its one array
block. The length argument is checked at the call boundary. The body assumes
the representation and performs no validation of arbitrary graphs.

## Proofs and control

* `Tree.lean` and `TreeStack.lean` in `Theseus/Framework` define the
  representation, child bounds, stack updates and pending forest. The
  invariant records the remaining subtrees, stack contents, visited count
  and room. A branch replaces a node by its two children. A null edge
  consumes a pending slot. The measure starts at `2*n + 1` and decreases by
  one on both paths, even when the stack grows.
* `TreeContract.lean` gives the public slice contract. `TreeMeasure.lean`
  tries weights 0 through 4 on remaining nodes plus stack depth. The first
  passing weight is 2. A universal proof checks both transitions. The layout,
  ghost projection, update equations and correspondence to C++ are supplied
  manually. Only the coefficient is inferred.
* `TreeBody.implementWith` uses the selected header and the existing range
  rules for both argument orders, both branch outcomes and every load and
  store. `implementation` uses the explicit measure. `optIn` uses the inferred
  measure on the same goal. `TreeCaller.caller` works over any program with
  the selected main entry and the public contract. `TreeLink` checks linkage,
  both proofs and safety. `TreeWitness.path` checks one run independently.
* In `shared.cpp`, the initializer at path `[0,0,0,6]` changes from 0 to 8.
  Row 8 now has two parents. `TreeDiagnostic.invalid` rejects this array for
  every shape, and `repeated` witnesses 4 visits instead of 3. Restore the
  zero to repair the representation. `TreeAudit` checks the proof dependencies
  of both arms, the open caller, witnesses, controls and imported modules.

## Focused replay

Use Bash at the repository root with the existing Theseus importer and
project dependencies built. The following commands create fresh translations
and then check them in read-only mode. Use a fresh external directory so
the generated modules cannot mask an unrelated case.

```bash
set -eu
export LEAN_NUM_THREADS=1
D=$(mktemp -d)
src=tests/framework/tree
tool=.lake/build/bin/theseus
for pass in --write ''; do
  "$tool" import "$src/tree.hpp" "$D/TreeLibrary.lean" --name Theseus.Tests.TreeInput.library --library --declarations $pass
  "$tool" import "$src/tree.cpp" "$D/TreeProgram.lean" --name Theseus.Tests.TreeInput.program --link "$src/tree.hpp" --declarations $pass
  "$tool" import "$src/shared.cpp" "$D/TreeShared.lean" --name Theseus.Tests.TreeInput.shared --link "$src/tree.hpp" --declarations $pass
done
for m in Tree TreeStack TreeContract TreeMeasure; do
  lake env lean -j1 -o ".lake/build/lib/lean/Theseus/Framework/$m.olean" "Theseus/Framework/$m.lean"
done
mkdir -p "$D/tests/framework"
check() {
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 -R "$2" -o "$1/$3.olean" "$2/$3.lean"' _ "$D" "$1" "$2"
}
for m in TreeLibrary TreeProgram TreeShared; do check "$D" "$m"; done
for m in TreeCaller TreeBody TreeLink TreeWitness TreeDiagnostic; do check "$src" "$m"; done
for m in KernelDeps AuditModules; do check . "tests/framework/$m"; done
check "$src" TreeAudit
LEAN_PATH="$D:${LEAN_PATH:-}" lake env leanchecker -v \
  Theseus.Framework.Tree Theseus.Framework.TreeStack Theseus.Framework.TreeContract \
  Theseus.Framework.TreeMeasure TreeCaller TreeBody TreeLink TreeWitness TreeDiagnostic TreeAudit
```

Expect nine axiom reports and ten replayed modules. These are individual development checks. The independent kernel witnesses
use fuel 1500 and 1800 respectively. A fuel cutoff leaves the witness
unresolved. It does not refute the contract.
