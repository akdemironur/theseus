# Inspecting a supplied arithmetic law module

The [proposal reader](selection.md) can identify the record of a law
review. It cannot check a Lean proof. This public test checks the contents
of a small arithmetic module and traces the use of both laws to two
concrete source updates.

The permitted input is [LawInputs](../../../tests/framework/transfer/LawInputs.lean).
The declarations forward the general multiplication order and nonnegativity
theorems from Lean's `Init`. The reviewer selects the two original names
independently. Neither theorem mentions a loop, step, or memory.
[LawBoundary.review](../../../tests/framework/transfer/LawBoundary.lean)
requires a nonempty one-to-one table, a unique owner for each declaration,
only `Init` imports and an exact count of declarations. Each monomorphic
theorem has the same type as the designated original. The only permitted
body is a direct reference, possibly under matching lambda binders applied
to their own variables in order. The comparison preserves the domains
and does not normalize away unused bindings.

[LawSteps](../../../tests/framework/transfer/LawSteps.lean)
uses both supplied laws with the actual [recurrence inputs](../recurrence.md).
The arithmetic bounds concern unbounded mathematical products. Both
results prove the corresponding signed runtime obligations independently.

| Judgment | Premise at update | Conclusion |
|---|---|---|
| `strideUpdate` | Closed form for `series`, fewer than 25,000 iterations, live scalar slots | Selected two-statement effect and new closed form, reading the old counter |
| `sumUpdate` | Closed form for `reverse_checksum`, fewer than 65,535 iterations, live scalar slots | Selected two-statement effect and new closed form, reading the incremented counter |

[LawAudit](../../../tests/framework/transfer/LawAudit.lean)
checks endpoint conversion against the two original update theorems.
Their old step and safety proofs must be absent from the new proof
dependencies. Both links must use the supplied inputs. The formulas
and the checked generic application rule remain available from
`RecurrenceCases`. Those supports and the closed-form premises are
outside the law module. These are interactive proofs of local updates.
They earn no credit as first attempts or for discovering the invariant.

## Controls and commands

The audit excludes an unlisted declaration, extra imports, a changed
type and two [hidden bodies](../../../tests/framework/transfer/LawHidden.lean)
with the requested types. It checks that the latter actually depend on
an instantiated transition or the checksum formula. A third type-correct
term carries a dormant step proof inside its first binder domain. Its
body still applies the correct primitive to the expected arguments.
The domain check rejects it.

Put the original `RecurrenceCases` and `RecurrenceSource` objects and
the root containing `tests/framework/AuditModules.olean` and
`tests/framework/KernelDeps.olean` on `LEAN_PATH`. Use the library
translation for this test. Set `out` to a new external absolute path.

```bash
set -eu
mkdir "$out"
src=tests/framework/transfer
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
set -- LawInputs LawSteps LawHidden LawBoundary LawAudit
for m
do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v "$@"
```

Five modules and eight named axiom reports passed. This procedure
assumes trusted source, a reviewed module and the pinned installation.
It checks theorem payloads in the admitted vocabulary. It cannot rule
out arbitrary elaborator side effects, identify all equivalent encodings
of an invariant or certify the rest of a future proof environment.
