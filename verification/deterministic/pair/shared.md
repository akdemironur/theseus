# Typed dependencies in the three local proofs

[Dependencies.lean](../../../Theseus/Framework/Dependencies.lean) checks
version 1 facts against the selected program, declaration key, structural
path and role. The root name identifies the input in reports. The program,
selection, actual path and role evidence do the logical work. A failed
lookup lives at a real enclosing declaration and carries the absent key
in its read. The ordered matches and constant bit are both checked.
Effects retain the two stores, cursor, ownership, guard and body proofs.
A false guard has a separate role. Plan validation additionally walks
each input, including layout uniqueness, successful focus, candidate
policy, arguments and settled substitution. Its projection proves the
input equation needed by the specialized resolver.

## Which fact was shared

[Shared.sourceB](../../../tests/framework/edits/Shared.lean) is one
declaration at B's destructor. Its producer projects the complete source
read of `ShiftTest.mapB`. The kernel dependencies of both `mappedB`
and `B.exampleNull` must reach that same declaration. The former uses
`Fact.binding` in the shifted selection and links the new program. The
latter uses `Fact.refresh` for the edited program, then reconstructs the
old seven-slot null arm and calls the selected destructor. The proof also
checks equivalent dispatch on arbitrary continuations. Neither consumer
uses the other's result. The edited reset has a different non-null sibling.

Replace the destructor body by skip at the same signature in the model
control `Pair.Rejection.leaky`. The shift now contradicts its source read.
The revalidator independently contradicts the first selected body. The
direct implementations reject the identical pair of claims. Additional
controls lose an absence on composition, change the selected policy and
point into the changed hit arm. These are proof controls on the fixed
inputs, with no claim about execution of an invalid C++ program.

| Consumer | Inputs still checked | Repeated work and results |
|---|---|---|
| Iterator hit | Selection, live cursor, operation laws and false guard | One stop, three slots with a nonempty suffix |
| List clear | Live or destroying phase, selected body and one advance | One fact gives both slot balance and deletion, plus the post-step projection of the old extent |
| Partial drain | Initial inventory, two true edges and final guard | The two equal payments cannot exchange ownership. The second result keeps the first deletion and the last node survives the paid stop |
| Transport | Two source reads, both layout maps and target links | Source B is shared. Target positions, fields, bodies, links and both local source proofs remain necessary |
| Count edit | Three source paths and two searches | Five leaves, one substitution and the miss proof. A hit path or priority change invalidates the old observation |
| Reset edit | Two calls, one layout, two statement paths and one policy | Six leaves. The destructor uses the same binding twice, during capture and when applying the reconstructed proof. Revalidation still compares the current ordered lookup |

[SharedLoops](../../../tests/framework/edits/SharedLoops.lean) derives
each effect from the original local laws. The partial example starts
from the real populated store. It does not use the earlier joint edge
proofs. The effect facts belong to their respective sites. They
do not share a declaration with the transported destructor.

## Local checks

Use the existing outputs of [the direct loops](../separate.md),
[transport](transport.md) and [the two edits](reuse.md). Keep the same
shell, set `objects` to the loop object directory, `ref`, `proofs`,
`edits` and `reuse` to the four corresponding absolute directories,
and `out` to an unused output directory. The two copies of
`tests.framework.KernelDeps` have identical source. The loop directory
takes precedence and must contain all the loop objects.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir "$out"
export LEAN_PATH="$out:$objects:$reuse/objects:$proofs/objects:$ref/oleans:$edits/oleans"
sha256sum --quiet -c "$reuse/inputs.sha256" "$reuse/checked.sha256" \
  "$proofs/objects.sha256" "$proofs/engine.sha256" "$proofs/consumers.sha256"
f=Theseus/Framework/Dependencies
lake env lean -j1 -o ".lake/build/lib/lean/$f.olean" "$f.lean"
for m in Direct SharedLoops Shared SharedAudit
do
  /usr/bin/time -v -o "$out/$m.time" lake env lean -j1 -R tests/framework/edits \
    -o "$out/$m.olean" "tests/framework/edits/$m.lean"
done
lake env leanchecker -v Direct
lake env leanchecker -v Theseus.Framework.Dependencies Shared SharedLoops SharedAudit
```

[SharedAudit](../../../tests/framework/edits/SharedAudit.lean) compares
ten pairs of kernel statement expressions and checks both transitive
closures against blocked and required dependencies. The direct modules
cannot consume the shared version. In the local development check all ten
pairs agreed. The modules printed ten direct and fifteen shared axiom
reports. The checker acknowledged all five named modules.

| Increment on the existing objects | Elaboration, seconds | Kernel process, seconds |
|---|---:|---:|
| Direct controls | 1.30 | 0.98 |
| Shared loops | 2.48 | |
| Shared selections and edits | 5.73 | |
| Cross-check | 1.84 | |
| Shared modules, engine and cross-check together | | 3.68 |

These are single observations with one Lean thread. The elaboration
column excludes the 128-line record module and all imported proofs.
The controls use existing direct proofs, including the reset parent.
The prototype reconstructs the null arm and checks more negative cases.
It still performs the specialized validation and adds location and
role checks. Keep the direct mechanisms as defaults. The local result
establishes statement preservation and one concrete shared read.
It does not establish an end-to-end saving or a persistent cache.

## Policy-only changes

The [inputs](../../../tests/framework/edits/PolicyInput.lean) keep the
same Count miss, three source sites, rule order, law names, costs, fuel
and disabled set. Only one priority increases. This removes rule-count
and fuel changes as explanations for invalidation.

| Change | Resolved answer | Stored plan |
|---|---|---|
| None | Same | Accepted |
| Raise registration 0 | Same in every component | Rejected |
| Raise registration 1 | Same laws, changed comparison priority | Rejected |
| Replace one of the two recorded reads | Unchanged recorded answer | Rejected for every possible current policy |

For every argument and replacement policy, the original receipt
matches precisely when that policy is unchanged. [The direct proof](../../../tests/framework/edits/PolicyDirect.lean)
uses the first recorded policy. [The role proof](../../../tests/framework/edits/SharedPolicy.lean)
uses the second through the focused occurrence. The latter needs the
original checked occurrence in the edited source. Both validations
exclude fresh resolution. The one-read mutations keep the other saved
read untouched. No policy can equal both conflicting reads.

[Fresh resolution](../../../tests/framework/edits/PolicyAnswers.lean)
runs in a separate module. [The audit](../../../tests/framework/edits/SharedPolicyAudit.lean)
checks direct imports, compares two pairs of theorem types, traverses
the proof closures and combines the results in `insufficient`. An
answer-only comparison would accept the first priority change. This is
an explicit limitation of answer-only invalidation, and a conservative
choice of dependency for this particular plan. The result does not
characterize all valid reuse under changes in priority.

Use the shared path above. Let `audit` contain the checked
`tests.framework.AuditParts` and its dependencies. The extra comparison
is independent of the original shared price inventory.

```bash
set -eu
mkdir "$policy"
export LEAN_NUM_THREADS=1 LEAN_PATH="$policy:$audit:$LEAN_PATH"
for m in PolicyInput PolicyDirect SharedPolicy PolicyAnswers SharedPolicyAudit
do
  lake env lean -j1 -DElab.async=false -R tests/framework/edits \
    -o "$policy/$m.olean" "tests/framework/edits/$m.lean"
done
python3 -IB verification/deterministic/development/phases.py call 1 record-policy "$LEAN_PATH"
```
