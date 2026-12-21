# Which destructor proof did each reader use?

The [shared dependency experiment](shared.md) uses the ordered read of
`OwnerCell::~OwnerCell` in `Pair.b`. The test here makes a second proof
of that very read from `ShiftTest.mapB.source`. It keeps the same version,
program, occurrence, declaration key and role. The second module does
not import the first. Its [mapping and dispatch proofs](../../../tests/framework/edits/SharedIdentity.lean)
also have identical statements and equal expression bodies after
renaming the five local declarations.

The [audit](../../../tests/framework/edits/SharedIdentityAudit.lean)
checks a single serialized occurrence and the expected imported module
for each named proof on these routes. It examines the arguments of
applications in the proof bodies, skipping binder annotations and
reducing lets and immediate lambda applications. Separate dependency
traversals check each root for forbidden shortcuts and assumptions.

* In `mappedB` the argument to `Transported.destroy` leads to `toAB`.
  The source argument to `Fact.binding` identifies the read.
* In `dispatch` the argument to `Fact.matches` leads to `reads`.
  Both the capture and the current application use `Fact.refresh`
  on the same declaration. Dispatch preserves the equality of the
  resolved answers and the equivalence of machine steps for every
  continuation. The original seven-slot `Shared.B.teardown` and its
  populated null example retain their own dependency checks.

| Map proof | Dispatch proof | Identity check |
|---|---|---|
| Original | Original | `Shared.sourceB` |
| Copy | Copy | `SharedIdentity.Copy.sourceB` |
| Original | Copy | Rejected by the first `#guard_msgs` |
| Copy | Original | Rejected by the second `#guard_msgs` |

All four combinations use valid individual proofs. The rejection is
specific to claiming one common declaration. The audit understands these
direct argument positions and proof shapes. It does not decide semantic
equivalence or necessity of arbitrary Lean subterms.

## Independent invalidations

The [specialized controls](../../../tests/framework/edits/SharedIdentityDirect.lean)
both use the same model mutation `Pair.Rejection.leaky`. One contradicts
the ordered source rows of the map. The other projects the destructor
from the saved reset plan and contradicts its first body. Neither uses
`OwnerReset.Replay.deletedBody` or the other control. The audit checks
both propositions against the original direct results and the independent
shared rejections. The shared readers each reach `Shared.sourceB`.

The absence control starts with the count comparison in A at function 9,
path `[1,1,0,0]`. In AB the focus and policy still validate.
`Absence.initial` also records a call whose lookup was empty.
`Absence.attach` shows a successful specialized match would supply that
whole replay role in AB. `Absence.reject` projects both replay facts to
input equalities and derives the impossible length equality `1 = 0`.
`Absence.negativeLookup` matches the [specialized control](../../../tests/framework/edits/Rejection.lean)
at exactly the same type.

## Focused reproduction

Use the environment and checked imports from [the local checks](shared.md#local-checks).
Keep `out` in `LEAN_PATH` and set `identity` to an unused absolute directory.
The modules read the existing native programs and need no generated change.

```sh
set -eu
mkdir "$identity"
export LEAN_NUM_THREADS=1 LEAN_PATH="$identity:$LEAN_PATH"
for m in SharedIdentityDirect SharedIdentity SharedIdentityAudit
do
  /usr/bin/time -v -o "$identity/$m.time" lake env lean -j1 -R tests/framework/edits \
    -o "$identity/$m.olean" "tests/framework/edits/$m.lean"
done
lake env leanchecker -v SharedIdentityDirect SharedIdentity SharedIdentityAudit
```

One development observation with the project search path already set
used 0.62 s for the two direct proofs, 1.93 s for the copy and absence
proofs, 4.70 s for the audit and 3.04 s for the three-module checker
process. Ten statement comparisons passed. The twelve printed axiom
reports listed only `propext`, `Classical.choice` and `Quot.sound`.
The source commands execute the audit and rejection tests. Named kernel
replay checks the compiled declarations. These increments exclude the
prerequisite proofs and imports' construction. They give no timing
comparison, new application credit or claim of native execution for
the model mutation.
