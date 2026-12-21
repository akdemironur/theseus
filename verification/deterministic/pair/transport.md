# Transport across the two declaration shifts

The [pair generator](README.md) creates independent source, aggregate
and executable programs. [LinkedShift](../../../tests/framework/LinkedShift.lean)
uses the two opposite include orders of the same client.

| Proof | Source | Destination | Checked local effect |
|---|---|---|---|
| `advance` | A function 1 | BA function 6 | Field d1 becomes d6. Both guard outcomes, both operand orders and the assignment preserve the bounded counter contract. |
| `destroy` | B function 1 | AB function 15 | Field d1 becomes d33. Both null and owned scalar paths preserve the exact entry event, release and cleanup order. |
| `resume` | B then A | AB | The destructor consumes B. A's issued resources survive until the native getter, absent from B, returns the original value. |
| `seven` | A and B inventory | AB | Both source layouts use d1. The relocated owner holds a live allocation containing 17. A retains 7. Both receiver slots retire. |

## How the proof travels

1. [Binding](../../../Theseus/Framework/Binding.lean) retains the complete
   ordered lookup, constant flag and first match. The noexcept query can
   read a later competitor. The destructor additionally binds its layout
   and member function type. [Shift](../../../Theseus/Framework/Shift.lean)
   checks the source and target positions and complete mapped body.
   [ShiftLink](../../../Theseus/Framework/ShiftLink.lean) carries a positive
   selection from the aggregate into the executable via `Header.Linked`.
   It uses uniqueness to exclude any later competing match.
2. [Transport](../../../Theseus/Framework/Transport.lean) renames field
   labels on blocks of the selected type. The bijection for a field is a
   transposition. Other types, addresses, lifetimes, generations, aliases,
   inventory keys and observable events are fixed. Equality of target
   and mapped source successor lists preserves every alternative and
   implies progress. `segment` follows the unchanged source proof to its
   live cut. `method` instantiates dispatch and lifts the source update
   under the arbitrary external frame, history and caller suffix.
3. [Region](../../../Theseus/Framework/TransportRegion.lean) and the
   [body combinators](../../../Theseus/Framework/TransportBody.lean)
   prove closure after dispatch. Numeric steps accept any result and
   both paths of the guard. Even terminal faults may be vertices of
   a region. The separate source proof rules them out. Memory lemmas
   commute the actual loads, writes, deletion and nested cleanup.
4. [Dependency checks](../../../tests/framework/TransportDeps.lean)
   require the two originals, the shared induction and the correct
   linked targets. They reject dependencies on the combined program
   in the source proofs and on the completed operations in the region
   proofs. Controls cover identical spelling with competing bindings,
   the wrong layout, dropped deletion, omitted choices, a stale value,
   duplicate ownership and swapped aggregates.

This proof class handles direct nullary methods with a single field and
a silent or lifetime-event word. Each source proof supplies its exact
endpoint, cost and indexed resource update. Only fall-through and value
return exit the fragment. Every additional active instruction needs an
edge proof. The target continuation itself remains opaque. The invocation
rule requires ordinary receiver dispatch. The destructor rule retains its
member cleanup and barriers.

These judgments start at local machine cuts. In particular `resume`
starts with the next receiver on the stack. The C++ main also constructs
and transfers objects, destroys the other owner, leaves the scope and
evaluates the getter receiver. Establishing that complete execution,
the independent consumer proofs, the comparison with manual realization,
and general package-wide declaration disjointness are separate work.

## Focused reproduction

From the repository root, build the pinned dependencies and native
importer. Run the [input commands](README.md), retaining `parent` and
`out`. Then use the following commands.

```sh
set -eu
export LEAN_NUM_THREADS=1
for f in Binding Transport TransportMemory Shift TransportRegion TransportBody ShiftLink
do
  file=Theseus/Framework/$f
  lake env lean -j1 -o ".lake/build/lib/lean/$file.olean" "$file.lean"
done
bash verification/deterministic/pair/proofs.sh "$out" "$parent/transport"
```

The last command checks the existing manifest on both sides of the
proof checks, records source and object hashes, and requires exactly
one kernel acknowledgement per requested module. The development check
covered 35 modules and 110 consumer axiom reports. Timings from this
check do not constitute a matched comparison.
