# Standalone method comparisons

The methods of the original A and B now have alternative proofs at the
same client cuts. All ten applications keep the caller proof, constructor
path and lifetime obligations fixed. Each [observation](../../../tests/framework/pair/CompareObservable.lean)
carries the full continuation theorem, `VerifiedMain`, safety of every
finite prefix, the exact set of outcomes and a two-way statement about
completed walks. Existence uses the execution witness for that main.

| Main | Direct or prefix | Manual | Search | Return | Slots | Destructor entries in order |
|---|---|---|---|---:|---:|---|
| A step | stepD | stepM | stepG | 4 | 7 | none |
| A refusal | refuseD | refuseM | refuseG | 10 | 8 | none |
| B transfer | transferD | transferM | | 12 | 15 | 6, 1 |
| B recovery | recoverD | recoverM | | 18 | 26 | 14, 6, 1 |

A slot count includes the reserved null block and retired positions.
The history theorem refers to the modeled event word. The constructor
and method proofs remain necessary to derive its content. These are
properties of four particular translated clients.

## A and its substitute

The [private field model](../../../tests/framework/pair/CompareAPrivate.lean)
starts at `Single.stepRun` and `Single.getRun`. It discharges the physical
effect, the indexed update and the decline at value 10 independently of
the [direct public method rules](../../../tests/framework/clients/AccumulatorMethods.lean).
The [manual proof](../../../tests/framework/pair/CompareAManual.lean) supplies
identity and all seven laws. The [matching proof](../../../tests/framework/pair/CompareAMatch.lean)
uses the same `Comparison.derive` as the [countdown comparison](countdown-comparison.md).
Of the 22 encodings, exactly `0 + n` passes for A. A pointwise zero-addition
proof converts the computed view back to the expected one. For C, the
search chose `10 - n`. Neither search derives the underlying physical rules.

The [two callers](../../../tests/framework/pair/CompareAResults.lean)
use the same constructor and retirement proofs for all three routes.
The [audit](../../../tests/framework/pair/CompareAAudit.lean) compares
the types at each cut, requires the relevant physical runs and rejects
dependencies on sibling arms. It checks each execution witness separately.
The older two-field alternative still needs an additional constructor slot.

## B and the common startup

[The original installation](../../../tests/framework/clients/OwnerSingle.lean)
derives a method record from the header and its literal link.
The [second installation](../../../tests/framework/pair/CompareOwnerManual.lean)
supplies the transfer binding, observation lookup, reset and constructor
selections, and destructor evidence on each executable. It preserves the
header link and self-transfer rule. Its method record has no dependency
on `Native.install` or `Install.methods`. The full client proof reuses
the original startup, which uses the linked constructor. This distinction
is checked at the method and caller cuts in the [dependency audit](../../../tests/framework/pair/CompareOwnerAudit.lean).
The [result types](../../../tests/framework/pair/CompareOwnerResults.lean)
retain reclamation, the public recovery protocol and the exact position
of the local destructor before both handle destructors.

## Cost and evidence

The nine new files contain 403 lines and 4,283 lexical tokens using
[the repository counter](../../../scripts/framework_measure.py) after
comment removal. All are handwritten. The cost of theorem checking is
separate from the code the user supplies to each route.

| File group | Lines | Tokens |
|---|---:|---:|
| Common observation | 29 | 291 |
| A private model and physical proof | 61 | 552 |
| A manual relation and links | 31 | 195 |
| A matching and links | 33 | 222 |
| A results and dependency audit | 96 | 1,290 |
| B explicit realization and links | 66 | 591 |
| B results and dependency audit | 87 | 1,142 |

The reused generic conversion and search cost 994 and 742 tokens.
The existing A methods module has 830 tokens including the shared physical
runs. The original B single and installation modules have 1,691 and
3,095 tokens including shared startup and additional controls. Whole-file
counts overlap in purpose. The paired driver must price shared work once.

On prepared development dependencies, the successful nine elaborations
took 24.78 seconds in total. One named replay took 12.71 seconds and
acknowledged all nine. The 27 axiom reports use at most `propext`,
`Classical.choice` and `Quot.sound`. During development two private proof
attempts needed a field rewrite and a singleton membership simplification.
One audit attempt used a reserved identifier. The corrected attempts and
failures are retained separately. The source files of each prepared
package matched the current files. These development measurements do
not establish an isolated build, a performance decision or a B1 verdict.

## Focused reproduction

Set `A` and `B` to the respective verified [package build directories](../packages/README.md).
Set `C` to the flat object directory containing `CompareCountdownRule`
and `CompareCountdownSearch`. Use Bash at the project root with the
existing support libraries. Set `out` to an unused absolute path.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$A/proofs:$A/native:$A/witness:$B/proofs:$B/native:$B/witness:$C:$(lake env printenv LEAN_PATH)"
src=tests/framework/pair
mods=(CompareObservable CompareA{Private,Manual,Match,Results,Audit} CompareOwner{Manual,Results,Audit})
for m in "${mods[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```
