# Derive the combined client's destructor history

This development example checks [combined.cpp](../../../examples/deterministic/combined.cpp)
with A included before B. In [DerivedCombined](DerivedCombined.lean) the caller
supplies the selected program, entry, fuel and public contract. The command
takes the local names, constructor arguments, branch bodies and source
locations from the translated entry. The old invocation is absent from
this proof. [DerivedCompare](DerivedCompare.lean) imports it separately and
checks equality of the open propositions by `rfl`.

The [paired construction proof](owners/README.md) also derives the
names and integer inside the ownership predicate and its provider.
It recovers the original open proposition in both orders.

## Reproduce

Use the pinned Lake environment from the repository root. Set `P` to the
absolute output of the [Both verification](../../../verification/deterministic/packages/README.md)
(`$work/check-pair` in that example) and `O` to a new absolute directory
outside the checkout. The package supplies the native tables, existing
consumer rules, provider proofs and a separate witness. Use its three
object directories as shown. These modules use flat names.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
test -f "$P/verified.json"
mkdir "$O"
src=tests/framework/derived
export LEAN_PATH="$O:$P/proofs:$P/native:$(lake env printenv LEAN_PATH)"
for name in DerivedShape DerivedCombined DerivedCompare DerivedProvider DerivedLink; do
  lean -j1 -R "$src" -o "$O/$name.olean" "$src/$name.lean"
done
export LEAN_PATH="$LEAN_PATH:$P/witness"
lean -j1 -R "$src" -o "$O/DerivedResults.olean" "$src/DerivedResults.lean"
leanchecker -v DerivedShape DerivedCombined DerivedCompare DerivedProvider DerivedLink DerivedResults
```

The focused check used Lean 4.37.1. All six modules replayed once. All 18
printed assumption lists were `[propext, Classical.choice, Quot.sound]`.
The source adds three scoped arithmetic notations and no operation or
tactic registrations. The link reports nine arguments, including the
shifted destructor and the constructor rule. The results check seven
endpoints and require `LinkedShift.destroy` and `Framework.Transport.method`
in the proof dependencies.

## What the derivation uses

* [DerivedShape](DerivedShape.lean) recognizes a counter, a sequence of
  guarded updates, one pair of handles with a transfer, and a final read.
  Parsing proposes a shape. `DerivedPair.selected` checks reconstruction
  of the complete imported body, including dispatch and operands.
* The public charges give one slot for main, four for the counter and one
  for each update. At the inner scope the source starts at this cursor.
  Its five slots include one new integer. The receiver follows, using
  four slots. Transfer, two destructor entries and the final read cost
  one each. The checked endpoint gives 19 slots and returns 7. The
  independent comparison fixes receiver 11 before source 6. Capturing a
  name fails decoding. Removing the update changes the proposed history
  and saves one slot in the model. This control makes no claim about a
  recompiled variant.
* The open rule still assumes accumulator operations, lifetime and
  stability, room and runtime conditions, owner operations, active storage,
  destruction and the paired constructor contract. In particular the
  original `Combined.Started` predicate retains its source and destination
  identities. The existing public rules and constructor costs were supplied
  by hand. Provider objects are available on the search path, but
  `DerivedCompare` checks that the open proof imports no listed provider
  modules and excludes the old proof, syntax builders and witness from its
  dependencies.
* The installer looks up the syntactic head of each premise. Direct lookup
  of `Shape.requireOwners` did not find `Combined.Declare`.
  [DerivedProvider](DerivedProvider.lean) supplies a handwritten alias
  at the definitionally equal type. [DerivedLink](DerivedLink.lean) uses
  this alias and the existing installer. The comparison module is absent
  from the link. [DerivedResults](DerivedResults.lean) uses the independent
  execution for the reverse implication of `traces` and to reject the
  reversed history. The forward implication uses the installed proof alone.

## Incremental source cost

The [project meter](../../../scripts/framework_measure.py) counts all
physical lines and excludes comments and whitespace from tokens. The six
files below are the entire added Lean source. Existing imports, provider
proofs, generated translations and documentation are outside this subtotal.

| Module | Lines | Tokens |
|---|---:|---:|
| DerivedShape | 91 | 1,074 |
| DerivedCombined | 52 | 540 |
| DerivedCompare | 54 | 530 |
| DerivedProvider | 13 | 40 |
| DerivedLink | 21 | 101 |
| DerivedResults | 52 | 487 |
| **Total** | **283** | **2,772** |

Within those counts, the invocation costs 28 tokens (lines 43–44), the
constructor alias 23 (lines 9–10) and the installation command 53 (lines
11–14). The shape decoder and these adapters remain chargeable. This is
a focused development comparison. It offers no reduction or whole-library
automation claim.
