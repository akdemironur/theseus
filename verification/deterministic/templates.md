# A fixed numeric invariant on six public loops

[TemplateFacts](../../tests/framework/synthesis/TemplateFacts.lean) offers
two sources of facts for the same physical proof. The fixed template takes
the step `d` and back-edge charge `f` from the selected loop's profile.
It uses the following conjunction directly, with the distance `x` and
iteration count `k` measured from entry.

```text
x ≤ size + (d − 1)     x = d·k     spent = f·k
```

The alternative retains the predicate returned by
[propagation](propagation.md). In each row below, the namespace is under
`Theseus.Tests.Templates`. Use `Series.template` for the fixed proof and
`Series.automatic .deletion` for one generated proof. The method argument
also admits `.branch`, `.widening`, `.conjunction` and `.constrained`.
The theorem `same` proves equivalence at every point. Neither proof uses
that theorem to import the other result.

| Namespace | Checked judgment on both routes | What the numeric proof supplies |
|---|---|---|
| [Stride](../../tests/framework/synthesis/TemplateStride.lean) | Indexed rule for the selected stride-three loop | Rounding at the final test, including zero iterations |
| [Series](../../tests/framework/synthesis/TemplateSeries.lean) | Full invocation of `series`, including an arbitrary caller resource | Exact iteration count and stride-two bound for the signed recurrence |
| [Erase](../../tests/framework/synthesis/TemplateErase.lean) | Buffer contract, all zeros and two slots | Successor and strict decrease for the remaining interval |
| [Scan](../../tests/framework/synthesis/TemplateScan.lean) | Traversal with the existing object operations and release continuation | Available room from spent slots, with exhausted and early stops distinguished |
| [Reverse](../../tests/framework/synthesis/TemplateReverse.lean) | Reverse operation in a linked program | Retired slots plus remaining nodes equal the original length |
| [Checksum](../../tests/framework/synthesis/TemplateChecksum.lean) | Full invocation of `reverse_checksum`, including the head update | From an existential slot count to exactly one private slot per node |

The array scan still charges two slots on exhaustion and three on a hit.
A hit can leave positive rank. The two [recurrence calls](recurrence.md)
retain their original input bounds of 50,000 and 65,535, signed runtime
checks and total costs of three and length plus three. The profile,
projection, guard and body proofs, nonlinear equations, identity and
ownership obligations remain supplied. Both reverse proofs use the same
[derived helper](auxiliary.md) through `AuxiliaryReverse.update`. Both
series proofs keep the original parameter and local source locations.
The comparison isolates numeric facts. It gives no independent comparison
of spatial search or helper discovery.

## Checks

[TemplateAudit](../../tests/framework/synthesis/TemplateAudit.lean) checks
the kernel types of both endpoints against each reference. It also checks
the two recurrence traversals against their propagation counterparts,
and the call results against the separate [deletion proofs](invariant.md)
that infer curves and a chain split. Further type checks use the explicit
erase and scan proofs and the existing reverse operation. For two of the
older declarations the audit permutes independent implicit parameters.
No precondition is discarded.

The audit inspects the proof terms after eta reduction to check the exact
dispatch to each common proof. Dependency walks require the physical steps
and the chosen source of facts. They exclude earlier complete judgments
and check declarations in all seven proof modules. Controls reject
excessive overshoot, a missing payment and a wrong site with an identical
numeric profile.

The application scripts adapt the six propagation proofs and two call
bridges. Counting each new Lean file once with the comment stripping and
token pattern of `scripts/framework_measure.py` yields 554 tokens in
`TemplateFacts`, 11,086 in the six application files and 1,513 in the
audit. These are incremental sources only. Imported support is outside
those counts. The two routes share most of this work, so these counts
cannot establish savings.

## Focused reproduction

Use the existing project toolchain and the objects from the
[propagation instructions](propagation.md) on `LEAN_PATH`, including
`PropagationControls`, both recurrence calls, `InvariantSeries`,
`InvariantList`, `AuxiliaryReverse` and `tests.framework.AuditModules`.
Keep the erase fixture's `Program` first among any flat modules of that
name. Set `out` to a new absolute directory. Run from the repository root
in Bash.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
src=tests/framework/synthesis
mods=(Template{Facts,Stride,Series,Erase,Scan,Reverse,Checksum,Audit})
for m in "${mods[@]}"; do
  lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

Expect 15 named reports containing only `propext`, `Classical.choice`
and `Quot.sound`, a silent audit and eight module replay messages.
