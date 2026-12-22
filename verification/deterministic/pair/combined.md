# One consumer with both header orders

[combined.cpp](../../../examples/deterministic/combined.cpp) advances
an accumulator from 6 to 7, transfers ownership of a dynamic integer
in a nested scope and reads the accumulator after both handles leave
scope. [CombinedResults](../../../tests/framework/clients/CombinedResults.lean)
proves that either link admits exactly the same terminating walks when
projected to the destructor word and outcome. Both produce 7, with
receiver 11 destroyed before source 6. The generation is zero for both.
Swapping the two entries, keeping 6 or inserting a spent slot into the
construction result fails. The caller is identical under both imports.
The crossed `Header.Linked` propositions are false.

## Boundaries

* [CombinedOpen](../../../tests/framework/clients/CombinedOpen.lean)
  proves the consumer against two abstract representations. It frames
  the accumulator through the nested scope, including the false branches
  excluded by the method posts. The inner declarations spend nine slots,
  the transfer one and destruction two. The scope exit restores all older
  blocks, keeps the twelve spent slots and removes the registrations.
* [CombinedMethods](../../../tests/framework/clients/CombinedMethods.lean)
  uses the shifted OwnerCell destructor in AB and the shifted advance
  in BA. Involutivity of the memory relabeling lets each transported
  rule accept arbitrary supported target heaps. The unshifted prefix
  methods use the original links. This route proves the shifted observer locally.
  The [additional link](assembly.md#reading-the-shifted-field) transports
  both accumulator operations from A.
* [CombinedDeclare](../../../tests/framework/clients/CombinedDeclare.lean)
  installs the two handles under an arbitrary outer frame. The grant
  requires prior blocks to be unchanged and validates the new tickets
  and cells against their actual heap. The two constructor temporaries
  on each path are already retired.
* [CombinedRealization](../../../tests/framework/clients/CombinedRealization.lean)
  gives every final continuation a single empty scope, no live blocks,
  19 block positions, the exact word and the result. The WP proves
  safety and constrains every terminating all-choice walk.
  [CombinedWitness](../../../tests/framework/clients/CombinedWitness.lean)
  separately exhibits each final outcome, each word and an allocation
  projection acquiring and releasing slot 7 with no live allocations at
  the boundary. These are existential projections. No universal
  termination or universal allocation-trace theorem is claimed.

## Focused commands

Use `ref`, `proofs` and `reuse` as in [owner.md](owner.md), `owner` for
that output and `acc` for the [accumulator output](accumulator.md).
Set `d` to an unused absolute path. The public stage uses only the two
public directories and project modules. Native selection, witnesses
and installation have separate import paths.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir "$d" "$d/public" "$d/link" "$d/reach" "$d/providers"
src=tests/framework/clients
check_combined() {
  lake env lean -j1 -R "$src" -o "$d/$1/$2.olean" "$src/$2.lean"
}
public="$d/public:$acc/public:$owner/public"
export LEAN_PATH="$public"
check_combined public CombinedClient
check_combined public CombinedOpen
export LEAN_PATH="$d/link:$public:$ref/oleans"
check_combined link CombinedBindings
check_combined link CombinedLinks
export LEAN_PATH="$d/reach:$ref/oleans"
check_combined reach CombinedWitness
unset LEAN_PATH
lake env lean -j1 -o .lake/build/lib/lean/Theseus/Framework/ShiftInverse.olean \
  Theseus/Framework/ShiftInverse.lean
export LEAN_PATH="$d/providers:$d/reach:$d/link:$public:$owner:$proofs/objects:$acc/providers:$ref/oleans:$reuse/objects"
set -- CombinedMethods CombinedIssue CombinedStart CombinedFacts CombinedDeclare \
  CombinedTotal CombinedRealization CombinedResults CombinedDeps
for m in "$@"
do
  check_combined providers "$m"
done
lake env leanchecker -v Theseus.Framework.ShiftInverse CombinedClient CombinedOpen \
  CombinedBindings CombinedLinks CombinedWitness "$@"
```

[CombinedDeps](../../../tests/framework/clients/CombinedDeps.lean) checks
16 transitive dependency conditions, including the shifted proofs
required in the universal conclusions and the exclusion of witnesses.
The focused development check validated 60 named reports and 15
module acknowledgements. The one-thread module check took 18.80 s on
the development objects. The proof of this caller is handwritten.
These checks establish no comparative timing or automation result.
