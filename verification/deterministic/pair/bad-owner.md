# One wrong return value breaks both OwnerCell clients

The [changed header](../../../tests/framework/pair/bad-owner/owner.hpp)
differs from [B](../../../examples/deterministic/b/owner.hpp) at the
successful return of `transfer_to`. Both assignments still execute.
The receiver gets the pointer and the source becomes empty, but the
method reports failure. Its earlier rejection branch is unchanged.

| Unchanged client | Original normal result | Reachable normal result after the edit |
|---|---:|---:|
| [Transfer](../../../examples/deterministic/transfer.cpp) | 12 | 1 |
| [Recovery](../../../examples/deterministic/recover.cpp) | 18 | 2 |

In recovery the first refusal is expected. The unexpected refusal follows
the reset, when the caller tries again. A single [execution witness](../../../tests/framework/pair/BadOwnerWitness.lean)
per client disproves the previous universal guarantee and exact outcome
equivalence. This test makes no uniqueness claim about the edited programs.

## What fails

The [binding proof](../../../tests/framework/pair/BadOwnerBinding.lean)
selects the method in both libraries and both new executables. The full
program equalities work in both directions, replacing only the final
Boolean literal at occurrence `[0,3,0]`. The signature, layout, source
locations and both main bodies are preserved. Both new links hold.
Neither executable links with the old library.

[The refutation](../../../tests/framework/pair/BadOwnerReject.lean)
reconstructs both constructor paths, live block inventories and ownership
tickets. It checks the unchanged read, reset and destructor rules on each
new executable. Supplying the old transfer guarantee at the original
concrete view would let the old open client derive a contradicted result.
`Owner.Bad.publicFailure` therefore excludes both executable-level specs.
The [dependency audit](../../../tests/framework/pair/BadOwnerAudit.lean)
forbids the original transfer rule, original executable proofs and the
sibling program in each individual refutation. See the [positive comparison](baseline-comparison.md)
for the original clients and their charges.

## Focused reproduction

From the project root, set `B` to the [B package](../packages/README.md)
build root containing `native` and `proofs`. Set `out` to an unused absolute
path. In Bash, preserve relative source labels by staging the inputs under
the original filenames. Keep the output outside the checkout.

```bash
set -eu
root=$PWD
src=$root/tests/framework/pair
e=examples/deterministic
header=$e/b/owner.hpp
mkdir "$out" "$out/input" "$out/generated" "$out/objects"
mkdir -p "$out/input/$e/b"
cp lean-toolchain "$out/input/"
printf 'name = "badOwnerInput"\n' >"$out/input/lakefile.toml"
cp "$e"/{transfer,recover}.cpp "$out/input/$e/"
cp "$src/bad-owner/owner.hpp" "$out/input/$header"
export CLANGXX=clang++-22 LEAN_NUM_THREADS=1
export LEAN_PATH="$out/objects:$B/proofs:$B/native:$(lake env printenv LEAN_PATH)"
(
  cd "$out/input"
  for variant in OwnerB TransferB RecoverB; do
    if [[ $variant == OwnerB ]]; then
      file=$header
      mode=(--library)
    else
      file=$e/${variant%B}.cpp
      file=${file,,}
      mode=(--link "$header")
    fi
    cmd=("$root/.lake/build/bin/theseus" import "$file" "$out/generated/Bad$variant.lean"
         --name "Pair.bad$variant" "${mode[@]}" --declarations --include "$e/b")
    "${cmd[@]}" --write
    "${cmd[@]}"
  done
)
generated=(BadOwnerB BadTransferB BadRecoverB)
proofs=(BadOwnerWitness BadOwnerBinding BadOwnerReject BadOwnerAudit)
for m in "${generated[@]}"; do
  lean -j1 -DElab.async=false -R "$out/generated" -o "$out/objects/$m.olean" "$out/generated/$m.lean"
done
for m in "${proofs[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/objects/$m.olean" "$src/$m.lean"
done
leanchecker -v "${generated[@]}" "${proofs[@]}"
```

The development record contains three native writes and three exact
readbacks. The four hand-authored Lean modules total 314 lines and 3,797
lexical tokens. The generated translations total 1,857 lines and 19,662
tokens. The header changes one line. Seven development attempts failed
and two earlier successful drafts were strengthened. The final 25 axiom
reports use at most `propext`, `Classical.choice` and `Quot.sound`. Named
replay acknowledged all seven modules in 7.36 seconds. These results
concern the imported semantics and give no additional positive body credit.
