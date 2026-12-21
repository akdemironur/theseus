# Two clients of two bounded accumulator implementations

Both implementations satisfy [the same interface](../../../tests/framework/AccumulatorPublic.lean).
The counter starts in the closed interval from zero to ten. A successful
advance adds one. Refusal keeps the value and permits no writes to
previous blocks. A const get returns the current value. Every call spends
one receiver slot with an empty event word.

| Program | Representation | Constructor charge | Calls | Slots after cleanup | Only reachable outcome |
|---|---|---:|---:|---:|---:|
| step | value | 4 | 2 | 7 | normal 4 |
| step | base and accepted | 5 | 2 | 8 | normal 4 |
| refuse | value | 4 | 3 | 8 | normal 10 |
| refuse | base and accepted | 5 | 3 | 9 | normal 10 |

Slot counts include the initial null slot and all retired indices.
Every block is absent after cleanup. Only the construction cost depends
on the representation in these two clients.

## Dependency boundaries

* [AccumulatorClient](../../../tests/framework/clients/AccumulatorClient.lean)
  takes a public view, method specification and lifetime contract. It
  proves the common check sequence by induction. The proof tracks all
  accumulated changes, preserves the local binding and consumes the
  issued representation on leave. The check at ten must fail. The calls
  before it must succeed. The two client statements retain the real
  branches, including each error return.
* [AccumulatorBindings](../../../tests/framework/clients/AccumulatorBindings.lean)
  selects both native header and executable pairs, their signatures,
  actual expressions, local identities and complete main bodies.
  Swapping headers fails despite matching method names.
* [AccumulatorMethods](../../../tests/framework/clients/AccumulatorMethods.lean)
  uses the original provider's local readiness and update proofs with
  the guarded method rules on a linked program. This is a literal
  prefix adapter. The separate [shift proof](transport.md) handles
  relocation. [AlternativeProvider](../../../tests/framework/clients/AlternativeProvider.lean)
  proves the two-field methods for any actual link. Both operand orders
  are covered. The bounds are on the sum and the incremented count.
  The base ticket never changes.
* Each lifetime proof binds the selected initializer in the executable,
  issues the actual inventory and discharges the reverse field cleanup
  and retirement after an arbitrary conforming sequence. Each link
  gives `Complete`, `VerifiedMain` and `NormalResult`. The stronger
  continuation in `Complete` receives exact slot usage and reclamation.
* [AccumulatorWitness](../../../tests/framework/clients/AccumulatorWitness.lean)
  proves reachability separately by the checked execution witness with
  fuel 256. Only [AccumulatorResults](../../../tests/framework/clients/AccumulatorResults.lean)
  combines the witnesses with the universal proofs. The four equivalences
  quantify over every outcome. Controls reject an unchanged success and
  incrementing through refusal.
* [AccumulatorDeps](../../../tests/framework/clients/AccumulatorDeps.lean)
  checks the required and forbidden declaration dependencies of the
  open consumers, bindings, providers, links, witnesses and results.

## Focused development commands

Use the [import](README.md) and [source proof](transport.md) outputs.
Here `ref` and `proofs` are those absolute directories and `d` is an
unused absolute directory. Run from the project root with the same pin.
The first command sequence exposes only the public object.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir "$d" "$d/public" "$d/native" "$d/providers"
sha256sum --quiet -c "$proofs/consumers.sha256" "$proofs/objects.sha256"
cp "$proofs/objects/AccumulatorPublic.olean" "$d/public/"
src=tests/framework/clients
check_client() {
  lake env lean -j1 -R "$src" -o "$d/$1/$2.olean" "$src/$2.lean"
}
export LEAN_PATH="$d/public"
check_client public AccumulatorClient
for m in A Alternative ClientStepA ClientStepAlternative ClientRefuseA ClientRefuseAlternative
do
  cp "$ref/oleans/$m.olean" "$d/native/"
done
export LEAN_PATH="$d/public:$d/native"
check_client native AccumulatorBindings
export LEAN_PATH="$d/native"
check_client native AccumulatorWitness
export LEAN_PATH="$d/providers:$d/public:$d/native"
cp "$proofs/objects/Accumulator.olean" "$d/providers/"
mkdir -p "$d/providers/tests/framework"
cp "$proofs/objects/tests/framework/KernelDeps.olean" "$d/providers/tests/framework/"
set -- AccumulatorLifetime AccumulatorMethods AccumulatorLink \
  AlternativeModel AlternativeProvider AccumulatorAlternativeLifetime \
  AccumulatorAlternativeLink AccumulatorResults AccumulatorDeps
for m in "$@"
do
  check_client providers "$m"
done
lake env leanchecker -v AccumulatorClient AccumulatorBindings AccumulatorWitness "$@"
```

The development check produced 63 named axiom reports, 22 transitive
dependency queries and 12 module acknowledgements. The dedicated
one-thread checker took 13.34 seconds. The clients still have handwritten
Lean proofs of the call sequence, branch and lifetime adapters. This
comparison establishes substitutability for these outcomes with explicit
constructor costs. It does not measure automatic client generation.
