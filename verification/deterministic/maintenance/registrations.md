# When an import changes getter resolution

The [shared module](../../../tests/framework/registrations/RegistrationBase.lean)
uses [HistoryInstall](../../../tests/framework/history/HistoryInstall.lean)
and the existing [diagnostic resolver](../../../tests/framework/diagnostics/Probe.lean).
The two `Selected.atReturn` bindings check the native getter, field,
ordered lookup and return expression at path `[0,0,0]`. Neither C++
translation changes between consumers.

| Getter | Position | Source | Rule after import |
|---|---:|---|---|
| `Pair.histBind` | 2 | `examples/deterministic/a/accumulator.hpp:16:37` | `Observers.loadA` |
| `Pair.histLayout` | 1 | `examples/deterministic/b/owner.hpp:11:38` | `History.movedRead` |

[Before](../../../tests/framework/registrations/RegistrationBefore.lean),
`Lean.labelled` returns an empty table. The two probes each report
`no-applicable-rule`, one unresolved goal and zero extraneous goals.
Both tactic attempts must fail. The same read judgments are provable
using the fallback instances `manualA` and `manualB`.

[After](../../../tests/framework/registrations/RegistrationAfter.lean)
adds one [import](../../../tests/framework/registrations/RegistrationImport.lean).
The same probes close with zero residuals. The attribute lists the two
rules in the order shown above. The repaired proofs use `cpp_apply_vc`
and feed the selected method observations. Separately, typeclass search
selects `installedA` and `installedB` at higher priority. The old
instances remain available. Both sets ultimately invoke the same
checked read theorems.

The [audit](../../../tests/framework/registrations/RegistrationAudit.lean)
checks the direct import change and inspects the applied constants and
arguments in all ten consumer and instance proofs. It permits eta
reduction and the identity cast from unfolding each VC abbreviation.
It checks the dependencies of both observations and the occurrence
bindings. The old snapshot, old labels alone, old providers alone and
reversed registration order all fail equality with the current capture.
The last rejection is conservative because these two read rules have
different targets.

This fixture records the complete ordered label list and the selected
provider for each fixed typeclass query. The snapshot is a necessary
environment check for this comparison. It cannot validate changed theorem
bodies behind the same name, arbitrary typeclass search traces or an
entire cached proof. The closed observations assume the original
readiness premises. The pointer result grants no extra ownership.

## Focused reproduction

Keep the [history inputs](history.md) including `HistoryInstall.olean`
on `LEAN_PATH`. Use the [paired probes](../applications/paired.md)
object root as `diag` and the object root containing
`tests.framework.KernelDeps` as `deps`. Set `out` to a new absolute
directory. The first root containing `tests/` takes precedence, so put
the two existing support objects together. Run in Bash at the project
root with the project toolchain and libraries in scope.

```bash
set -eu
mkdir "$out"
p=tests/framework
mkdir -p "$out/support/$p/diagnostics" "$out/objects"
for m in diagnostics/Probe KernelDeps; do
  root=$deps
  if [ "$m" = diagnostics/Probe ]; then root=$diag; fi
  cp "$root/$p/$m.olean" "$out/support/$p/$m.olean"
  cmp "$root/$p/$m.olean" "$out/support/$p/$m.olean"
done
export LEAN_NUM_THREADS=1 LEAN_PATH="$out/objects:$out/support:$LEAN_PATH"
src=$p/registrations
mods=(Registration{Base,Before,Import,After,Audit})
for m in "${mods[@]}"; do
  lean -j1 -R "$src" -o "$out/objects/$m.olean" "$src/$m.lean" > "$out/$m.log"
done
leanchecker -v "${mods[@]}"
```

Expect three environment records, four probe rows, ten term applications,
15 named axiom reports and five module acknowledgements. The axiom
reports use only `propext`, `Classical.choice` and `Quot.sound`.
