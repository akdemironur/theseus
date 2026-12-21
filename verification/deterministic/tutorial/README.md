# Verify a slice update and change its implementation

The [header](stamp.hpp) writes 6 into a caller-owned slice. The
[consumer](main.cpp) passes three middle cells of `[11, 4, 9, 1, 13]`.
The two outer cells must survive, so the final sum is **42**. You will
verify the consumer before proving the loop, diagnose a wrong invariant,
then reuse the same consumer proof after editing the C++ expression.

## 1. Import both translation units

Start at the repository root in Bash or Zsh. Use an existing build of
Theseus, its [pinned Lean](../../../lean-toolchain) and its dependencies
with Clang 22 on Linux. These commands use a new external directory,
the native importer and Lean. They need neither Python nor a network
connection. Keep the same shell for all steps.

```sh
set -eu
root=$PWD
src="$root/verification/deterministic/tutorial"
d=$(mktemp -d)
mkdir "$d/old" "$d/new"
cp "$src"/Stamp*.lean "$d/"
cp "$src/stamp.hpp" "$src/main.cpp" "$d/old/"
cp "$src/revised/stamp.hpp" "$src/main.cpp" "$d/new/"
tool="$root/.lake/build/bin/theseus"
export CLANGXX=clang++-22 LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN=$(cat "$root/lean-toolchain")
export LEAN_PATH="$d:$root/.lake/build/lib/lean:$root/.lake/packages/iris/Iris/.lake/build/lib/lean:$root/.lake/packages/Qq/.lake/build/lib/lean:$root/.lake/packages/batteries/.lake/build/lib/lean"
translate_stamp() {
  "$tool" import "$@" --write
  "$tool" import "$@"
}
check_stamp() {
  lean -j1 -DmaxHeartbeats=25000000 -R "$d" -o "$1.olean" "$1.lean"
}
cd "$d/old"
translate_stamp stamp.hpp "$d/StampHeader.lean" --name Stamp.library --library
translate_stamp main.cpp "$d/StampMain.lean" --name Stamp.original --link stamp.hpp
cd "$d"
```

Each write is followed by a read-only freshness check. Look in
`StampHeader.lean` for `_Z5stampPii`, the actual key of the selected
function. The first import has no main. The second checks the include
and translates the linked program.

## 2. Verify the independent consumer

```sh
check_stamp StampSpec
check_stamp StampMain
check_stamp StampClient
```

[StampSpec](StampSpec.lean) gives a [range contract](../../../Theseus/Framework/RangeCall.lean)
for any owned slice of signed-int length, including zero, with room for
two parameter slots. It returns the slice at the same location and
generation. `Stamp.meaning` proves the public result equals mapping each
element to 6. `registered` exposes this one contract through the range
client interface. There is no implementation theorem in scope.

[StampClient](StampClient.lean) calls `cpp_client` under two hypotheses,
a matching main entry and the public API. The range call proof splits off
the prefix and suffix and restores them. The theorem quantifies over
programs, so the implementation can change while the main entry stays
fixed.

## 3. Diagnose and repair the loop

```sh
check_stamp StampHeader
check_stamp StampModel
check_stamp StampProvider
```

[StampModel](StampModel.lean) represents a partially processed slice by
its untouched first `j` cells followed by the marked suffix. Its equality
to the [countdown model](../../../Theseus/Framework/InvokePlan.lean)
lets the proof reuse the start, width, update and finish laws.

Try marking the suffix with **7**. This is a coherent list model, but
the store in the program writes **6**. On input `[4]` the last iteration
produces `[6]` where the mistaken invariant requires `[7]`.
`Stamp.broken` proves this counterexample. The [provider](StampProvider.lean)
also rejects the wrong countdown against the imported loop.

The provider opens the proof to show the repair. Look for this output
from `cpp_goal "next.footprint"`.

```text
footprint stamp.hpp:6:9 – stamp.hpp:6:23, Theseus.Framework.VC.advance
slice input ((model 6).image xs (j + 1)).set (j + 1 - 1) 6, slots 2
```

At that site the proof must show the updated slice equals the next
loop image. A step law for 7 fails. The local repair supplies exactly
`(model 6).step xs j bound` through `cpp_replay "next.footprint"`.
The other obligations still check the initial state, index bound,
decreasing count, stack charge and final contents.

## 4. Change the body and relink

The [edited header](revised/stamp.hpp) computes `5 + 1` instead of using
a literal. The importer retains the addition. The [new proof](StampEdit.lean)
reselects the definition and uses `cpp_countdown` with the same model.

```sh
cd "$d/new"
translate_stamp stamp.hpp "$d/RevisedHeader.lean" --name Stamp.revision --library
translate_stamp main.cpp "$d/RevisedMain.lean" --name Stamp.changed --link stamp.hpp
cd "$d"
check_stamp RevisedHeader
check_stamp RevisedMain
check_stamp StampEdit
check_stamp StampWitness
check_stamp StampLink
check_stamp StampAudit
```

[StampLink](StampLink.lean) proves the old header cannot link to the
changed translation. Both selected signatures agree, both main entries
are definitionally equal and each body supplies the same contract.
`Stamp.safe` and `Stamp.safeEdit` prove progress and normal-result safety.
[Separate execution witnesses](StampWitness.lean) show that 42 is
reachable in each version.

The [audit](StampAudit.lean) should print “Checked the caller, providers,
links, adequacy and witnesses.” It tests loss of the interface instance,
checks required and forbidden proof dependencies and prints the axioms
of both exact outcome theorems and a refutation of 41. The checked
examples used `propext`, `Classical.choice` and `Quot.sound`.

## 5. Check the compiled proofs

From the same shell, replay the twelve modules of this example. The
checker should acknowledge every name exactly once. Order may vary.

```sh
leanchecker -v StampSpec StampMain StampClient StampHeader StampModel \
  StampProvider RevisedHeader RevisedMain StampEdit StampWitness StampLink StampAudit
```

The development check found 81 declarations in these twelve objects
and acknowledged all twelve. The imported Theseus and Lean libraries
are prebuilt. The [two-package workflow](../edit-package/workflow.md)
covers a separate consumer and a declaration shift.
