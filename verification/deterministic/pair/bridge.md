# Install a projected consumer without a constructor alias

The [open combined client](../../../tests/framework/derived/DerivedCombined.lean)
requires `Shape.requireOwners r p b ctor W`. The public provider states
`Combined.Declare p b ctor W`. The usual installer indexes on the head
constant. The [original derivation](../../../tests/framework/derived/README.md)
used a handwritten theorem to expose the requested head.

[BridgeLink](../../../tests/framework/derived/BridgeLink.lean) opts into a
general conversion step around the existing installation command.

```lean
open scoped ContractBridge in
cpp_install Consumer consumer (Pair.clientAB,projected.result) :
  Owner.Client.Complete Pair.clientAB projected.result projected.slots (projected.history ab.b)
  from [CombinedMethods, CombinedTotal, OwnerBindings, CombinedDeclare]
  via Owner.Client.Complete.verified
```

[BridgeMode](../../../tests/framework/derived/BridgeMode.lean) imports
`Theseus.Framework.InvokeClient` alone. It takes predicate names and
arities from public monomorphic theorem applications in the listed
modules. For each explicit proposition in the open type it tries the
predicate on a suffix of the original arguments. Each alternative must
typecheck and be definitionally equal in the current local context.
Competing heads are rejected in this step. If no alternative fits, the
original input remains. Equality premises retain their original types.
The kernel checks the entire rebuilt type for conversion to the caller's
type before the installer receives an identity cast.

The owner view is still abstract at this point. Dropping the initial
shape argument is justified only when the entire constructor premise
agrees, including both statements, room, `Started`, the source and
receiver resources and their values. The ordinary installer still
resolves the nine explicit arguments. The final argument is
`Combined.Install.declareAB` itself.

[BridgeControls](../../../tests/framework/derived/BridgeControls.lean)
inspects all nine applied heads in the proof term, checks the exact
caller and constructor argument, and exercises three controls. Omitting
the provider leaves the input unchanged. Increasing the payload blocks
the conversion. Supplying the original head as a competing alternative
makes the conversion ambiguous. These are tests of predicate selection.
[BridgeResults](../../../tests/framework/derived/BridgeResults.lean)
checks eight endpoints and their dependencies, excludes the alias and
the earlier installations, and proves exact trace agreement. Every
terminating path returns 7 with the receiver at 11 destroyed before
the source at 6. The installed contract retains the exact 19 slots.
The reverse trace implication and the reversal rejection use the
independent execution witness.

## Reproduce

Use the same verified Both package directory `P` and the two compiled
open modules `DerivedShape` and `DerivedCombined` in `O` from the
[derivation instructions](../../../tests/framework/derived/README.md).
Set `out` to a new absolute directory. The bridged and original
installations export the same names. Keep them in separate import graphs.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
test -f "$P/verified.json"
mkdir "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$O:$P/proofs:$P/native:$(lake env printenv LEAN_PATH)"
src=tests/framework/derived
for m in BridgeMode BridgeLink BridgeControls; do
  lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
export LEAN_PATH="$LEAN_PATH:$P/witness"
lean -j1 -R "$src" -o "$out/BridgeResults.olean" "$src/BridgeResults.lean"
leanchecker -v BridgeMode BridgeLink BridgeControls BridgeResults
```

Expect one head conversion in the installer, confirmed independently
in the controls, eight named axiom reports using only `propext`,
`Classical.choice` and `Quot.sound`, and four replay acknowledgements.

## Scope and cost

The step handles a named caller and an ordered suffix of arguments.
It considers up to 24 distinct modules, 128 distinct candidate heads
with arities and 32 binders. It does not permute arguments or invent
new providers. The decoder, public contract, physical constructor proof
and other provider proofs remain supplied.

The project lexical meter counts 713 tokens in the reusable mode, 103
in the link, 465 in the controls and 774 in the results. These are
incremental source counts. Removing the 23-token constructor alias on
this one link gives no overall source saving.
