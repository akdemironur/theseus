# Replacing A with a countdown at the same cost

The [third header](../../../tests/framework/pair/equal/accumulator.hpp)
stores remaining capacity. The initializer computes `10 - initial`.
At zero capacity `advance` refuses without writing. Otherwise it uses
prefix decrement. The observer subtracts the field from ten. The two
[original](../../../examples/deterministic/step.cpp)
[clients](../../../examples/deterministic/refuse.cpp) and the compiled
[consumer proofs](../../../tests/framework/clients/AccumulatorClient.lean)
remain unchanged.

| Client | Private initial value in A | Private initial capacity | Constructor | Methods | Final slots | Only outcome |
|---|---:|---:|---:|---:|---:|---|
| step | 3 | 7 | 4 | 2 | 7 | normal 4 |
| refuse | 9 | 1 | 4 | 3 | 8 | normal 10 |

The constructor spends one slot each for the object, its field, the
receiver and the by-value argument. Final slot counts include the initial
null entry and retired indices. Both complete proofs restore the outer
scope and reclaim every block. The [two-field alternative](accumulator.md)
still consumes five slots in construction and fails this cost match.

## Public contract and proof boundary

* [EqualProvider](../../../tests/framework/pair/EqualProvider.lean)
  selects the constructor, methods and field from the native declaration
  table. The new field `remaining` occupies the same physical slot and has
  the same imported ID, type and offset as A's `value`. This allows reuse
  of the one-field receiver layout and ticket agreement. The ticket
  contains `10 - n`. The address, support predicate and permitted write
  location are unchanged. `accepts` derives the private input interval
  from every public `Bound n`. `reflects` proves the next capacity,
  response, refusal condition and observer result. The indexed rules
  use these laws with new invocation and update proofs on an arbitrary
  actual header link. Each call has an empty word, one retired receiver
  slot, the original room and ordinary continuation conditions, and the
  caller's arbitrary frame. Refusal and observation preserve old blocks.
* [EqualBindings](../../../tests/framework/pair/EqualBindings.lean)
  uses the existing selection query and checks both `Header.Linked`
  witnesses. It verifies the complete main functions, extracted plans
  and method keys against A by reflexivity. The open clients instantiate
  the previously compiled `step` and `refuse` at the new native inputs.
* [EqualLifetime](../../../tests/framework/pair/EqualLifetime.lean)
  proves the subtraction initializer from evaluated operands, the checked
  binary orders and the actual field write. A fresh ticket batch connects
  publication to the public value. The original one-field leave proof
  consumes the capacity representation. [EqualLink](../../../tests/framework/pair/EqualLink.lean)
  checks constructor entry and installation for each selected declaration
  and obtains `Complete`, `VerifiedMain` and `NormalResult`.
* [EqualWitness](../../../tests/framework/pair/EqualWitness.lean)
  independently proves reachability with fuel 256. [EqualResults](../../../tests/framework/pair/EqualResults.lean)
  gives both outcome equivalences and pairs the exact complete judgments
  at equal cost. The original and new executable imports have different
  initial field values. The stale header control compares the assignment
  and decrement operators at the same expression path. The BA control
  checks the guard field moving from `d1` to `d6` under the same method
  name and signature. Both literal prefix claims fail there. Other
  controls reject demanding positive capacity on refusal, admitting a
  false success, a fifth constructor slot and the refusal error return.
* [EqualAudit](../../../tests/framework/pair/EqualAudit.lean)
  checks the dependencies of the unchanged clients, bindings, new
  provider, linked proofs, independent witnesses and exact outcomes.
  The provider imports A's representation module. Its checked proof
  closure excludes the old method proofs and old installed results.
  The exact outcome comparisons intentionally join the previous results.

## Focused commands

Start at the project root with the pinned executable and the objects from
[the accumulator proof](accumulator.md) and [native pair](README.md)
available. Set `a` to the accumulator proof directory with `public`,
`native` and `providers`, and `ref` to the native pair directory. Use
Bash and a new absolute directory `d`.

```bash
set -eu
mkdir "$d" "$d/objects" "$d/native"
export LEAN_NUM_THREADS=1 LEAN_PATH="$d/objects:$a/public:$a/native:$a/providers"
src=examples/deterministic
header="$src/accumulation.hpp"
base=tests/framework/pair
native() {
  local mod=$1 name=$2 source=$3
  shift 3
  local flags=(import "$source" "$d/native/$mod.lean" --name "$name" "$@"
    --declarations --include "$src" --include "$base/equal")
  .lake/build/bin/theseus "${flags[@]}" --write
  .lake/build/bin/theseus "${flags[@]}"
  lake env lean -j1 -R "$d/native" -o "$d/objects/$mod.olean" "$d/native/$mod.lean"
}
native EqualA Pair.equalA "$header" --library
native EqualStep Pair.equalStep "$src/step.cpp" --link "$header"
native EqualRefuse Pair.equalRefuse "$src/refuse.cpp" --link "$header"
cp "$ref/oleans/ClientBA.olean" "$d/objects/"
set -- EqualBindings EqualProvider EqualLifetime EqualLink EqualWitness EqualResults EqualAudit
for mod in "$@"
do
  lake env lean -j1 -R "$base" -o "$d/objects/$mod.olean" "$base/$mod.lean"
done
lake env leanchecker -v EqualA EqualStep EqualRefuse "$@"
```

The development check produced three native readbacks, 44 axiom reports
using only the project allowlist, 11 transitive dependency checks and ten
named module replay acknowledgements. The constructor proof applies to
the two selected public declarations. The method contracts quantify over
every bounded value. The result is scoped to these two consumers.
The representation relation, spatial update and constructor proof still
require handwritten work. Pricing that work requires a separate comparison.
