# A single ledger for IntList and UniqueInt

The [aggregate](../../tests/framework/views/mixed_list.hpp) puts IntList
before UniqueInt. The [caller](../../tests/framework/views/mixed_list.cpp)
declares a list, an owner and another list, pushes 6 into the older list,
then queries all three. The result is 42. This exercise uses the public
mixed class models and the existing `Together` provider.

[MixedTable](../../Theseus/Framework/MixedTable.lean) projects one ordered
inventory into two tagged subsequences. It proves the interleaving of names,
owned roots and pending exits, the sum of charges, support partition,
resource regrouping and the precise remaining-block law. Separation and
one live cover are required for the exclusive split. Regrouping resources
does not permit reordering the destructor calls.

[MixedList](../../tests/framework/views/MixedList.lean) contains the open
`cpp_client` proof. Its first command also checks missing and duplicate
local registrations against the same imported declaration. Further
controls reject the wrong tag, omission of the owner, a garbage block
and grouping the two list cleanups together.

[MixedLink](../../tests/framework/views/MixedLink.lean) checks the 16
header functions followed by main. The list uses its existing prefix
link. UniqueInt's member moves from `d0` to `d11`. A checked field
permutation recovers the original ownership laws. Construction, get and
destruction use the aggregate definitions directly. The linked proof
establishes safety and the exact set of terminating outcomes.

The final inventory has roots 7, 4 and 1 in cleanup order. Cleanup
spends six slots, so a covered frame with 21 positions finishes with
27 and no live blocks. Outside the cover the remaining-block theorem
still protects unrelated blocks.
[MixedWitness](../../tests/framework/views/MixedWitness.lean) supplies
an independent terminating walk with these three destructor entries
and a separate projection acquiring and releasing node 12. These
observations are existential. The general destructor table permits
arbitrary event words consistent with the concrete steps.

## Focused reproduction

Use the existing pinned native executable and project dependencies.
Choose an unused absolute directory `out`. Follow the import and Lean
commands at the top of [MixedList](../../tests/framework/views/MixedList.lean),
including both read-only import checks. Retain the same `out` and
`LEAN_PATH` for the following steps.

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_PATH="$out"
mkdir -p "$out/tests/framework"
lake env lean -j1 -R . -o "$out/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
for m in MixedWitness MixedAudit
do
  lake env lean -j1 -R tests/framework/views -o "$out/$m.olean" "tests/framework/views/$m.lean"
done
lake env leanchecker -v Theseus.Framework.MixedTable MixedHeader MixedSource \
  MixedList MixedLink MixedWitness MixedAudit
```

[MixedAudit](../../tests/framework/views/MixedAudit.lean) checks eight
dependency conditions, including the actual summed destruction proof
and the absence of private implementation dependencies from the open
client. The focused checks validated 28 named reports. The one-thread
module checker acknowledged seven modules in 7.74 s on development
objects. Installation of the shifted owner is manual.
