# Removing one numeric inference component

[RemoveSites](../../tests/framework/synthesis/RemoveSites.lean) gives
four proofs at each of the six [existing template judgments](templates.md).
For example, these two proofs both verify the full checksum invocation.

```lean
import RemoveSites
open Theseus.Tests.Templates
theorem inferChecksum : Checksum.Goal := by infer_all .checksum using Checksum.invocation
theorem repairChecksum : Checksum.Goal := by omit_fields .checksum using Checksum.invocation
```

The [probe](../../tests/framework/synthesis/RemoveMode.lean) checks the
count and type of every open proposition after the physical application,
then supplies its explicit proof in the same context.

| Arm | Open propositions per site | Repair | Total over six sites |
|---|---|---|---:|
| `infer_all` | None | None | 0 |
| `omit_rank` | Strict descent on every back edge | `manualDrop` from a positive pace | 6 |
| `omit_invariant` | Initial and preserved upper bound | `capStart`, `capNext` | 12 |
| `omit_fields` | Initial and preserved pair of affine equations | `fieldsStart`, `fieldsNext` | 12 |

The explicit arms each disable one component before search. Each missing
proposition also fails a local assumption attempt. These are deliberate
omissions. The count measures outstanding proof obligations at this
interface, without claiming a solver exhausted every alternative.

## What changes

[RemoveFacts](../../tests/framework/synthesis/RemoveFacts.lean) splits
the [branch propagation](propagation.md) tests into three independent
lists of coefficients from zero through four. For distance travelled
`x`, input length `n`, iteration index `k`, pace `d` and fee `f`, the
invariant component selects upper bounds implying `x ≤ n + (d - 1)`.
The field component selects `x = d*k` and `paid = f*k`. Both receive
universal initialization and step proofs. The rank search tests fixed
size, distance travelled, spent slots, elapsed iterations and remaining
distance in order on one abstract back edge. Only the last survives.
`checkedDrop` derives positive pace and proves strict decrease of the
required `n - x` on every back edge. The comparison keeps this rank
interface fixed. A hit in object search can still stop at positive rank.

Here fields mean numeric progress and paid slots. The user still provides
the profile, physical projections, site, actual guard and body proofs,
ownership, shape and nonlinear equations of each template. This gives
the stride rule, two full invocations, the erase contract, the scan
traversal and the linked reverse operation. It does not remove the
[physical frame and shell derivation](physical.md). The series and
checksum invocations retain their respective bounds of 50,000 and
65,535 and charges of three and length plus three.

[Controls](../../tests/framework/synthesis/RemoveControls.lean) prove
equivalence with all five existing numeric methods at every abstract
point. They separate a missing bound from missing affine constraints,
reject a three-slot payment for a four-slot scan advance and show that
elapsed iterations fail the decrease test. The [audit](../../tests/framework/synthesis/RemoveAudit.lean)
compares 24 theorem types to the fixed templates, checks the physical
application and its inputs, and excludes the disabled searches, other
repairs and earlier complete proofs from the respective dependencies.

## Separate check on shape and arithmetic

The same controls also set one budget to zero in the existing
[candidate deletion](invariant.md) procedure. With ranks disabled,
each operation reports five omitted ranks and a missing distance or
remaining-chain measure. With atoms disabled, series reports 35 omissions
and checksum reports 37. Both lack a curve. All four incomplete scripts
fail the checker.

Explicit repairs replace just the missing rank or the list of five or
seven retained atoms. Omitting the reversed chain identity still fails.
The repaired conjunctions pass universal preservation and strict decrease.
Their four types match the original `InvariantSeries.advance` and
`InvariantList.advance` by kernel conversion. This second check ends at
the mathematical step. It supplies no new invocation measurement.

## Reproduction and effort

Use the built project and the [template prerequisites](templates.md),
with the six template applications, `InvariantSeries`, `InvariantList`
and `tests.framework.AuditModules` available on `LEAN_PATH`. Keep the
erase `Program` first among flat modules with that name. In Bash at the
repository root choose a new absolute `out` directory.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
src=tests/framework/synthesis
mods=(Remove{Facts,Mode,Sites,Controls,Audit})
for m in "${mods[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

The focused run produced 24 residual reports, 45 named assumption
reports limited to `propext`, `Classical.choice` and `Quot.sound`, a
silent audit and five named replay acknowledgements. The [source
meter](../../scripts/framework_measure.py) counts 4,507 tokens in these
five new files, respectively 1,339, 451, 508, 1,278 and 931. In the
first file, the bound, field and rank generators with proofs take
160, 335 and 217 tokens. Their explicit replacements take 71, 72 and
45, plus 47 once for the shared explicit predicate adapter. The remaining
392 cover common definitions, assembly, setup and assumption checks.
These costs exclude the imported templates, engines and native modules.
There is no paired timing, net saving or independent transfer result.
