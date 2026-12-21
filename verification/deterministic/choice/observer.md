# Declaration reuse inside the rebuilt modules

Both edited modules contain a changed parent and an independently
selected `get`. All three arms reuse the same getter proof. This fixes
the declaration boundary and lets the comparison isolate the work
inside the parent. The [two edits](../pair/edits.md) change Count's
hit increment and Reset's handling of the saved pointer.

* **declaration** recomputes the ranked choices and elaborates the
  original local implication.
* **choices** uses the recorded ordinals and elaborates the same
  implication. The tape has to satisfy the original policy.
* **subproof** also reopens the [old proof](retained.md) of the
  miss or null case. The parent still proves the local premises,
  checks the new selection, reconstructs the hit or nonnull sibling
  and applies `Plan.Checked.exchange`.

[OldGetter](../../../tests/framework/observation/OldGetter.lean)
applies each abstract proof to its original lookup. Its support library
contains both translations. [GetterExport](../../../tests/framework/observation/GetterExport.lean)
recovers the body from the applied declaration and checks the decoded
proof against its type. The two payloads contain 3,053 and 3,565 bytes.
The consumer imports neither producer module. It proves the current
`Selected` record, including the body, unique resolution and layout.
[GetterData](../../../tests/framework/observation/GetterData.lean)
checks the application to the new program, definition, field and
local selection in the instantiated context. The kernel checks the
resulting theorem on installation.

[GetterAudit](../../../tests/framework/observation/GetterAudit.lean)
checks the argument positions and the actual stored proof bytes in
the compiled observer, inspects dependencies and links the independent
two-read client to each current getter. A type-correct proof bypassing
the local evidence fails the structural test. Other controls reject
a changed getter body, a duplicate binding, both original programs as
targets of the new applications and the wrong method key.

## Costs of the changed parents

One development observation per arm, in raw Lean heartbeats.
[Elaboration](command-cost.md) includes reading and validation, including
the explicit kernel check on reopened terms. The search and declaration
checking columns are disjoint from elaboration. Raw is the sum of these
three disjoint costs. The independent observer is excluded here.

| Case | Arm | Visits | Search | Read | Validation | Checking | Elaboration | Raw |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Count | declaration | 6 | 398119 | 0 | 176200 | 1172228 | 11712950 | 13283297 |
| Count | choices | 0 | 0 | 1666 | 206480 | 1176510 | 11739989 | 12916499 |
| Count | subproof | 0 | 0 | 32258 | 1092709 | 1177810 | 11062203 | 12240013 |
| Reset | declaration | 2 | 932324 | 0 | 1168333 | 1254245 | 8397228 | 10583797 |
| Reset | choices | 0 | 0 | 1604 | 1202091 | 1258279 | 8425285 | 9683564 |
| Reset | subproof | 0 | 0 | 131771 | 1765042 | 1203106 | 6389241 | 7592347 |

Count visits `Count.Cursor.test`, `Count.Readable.compare` and
`Count.Cursor.advance` twice, selecting ordinals 1 and 2. Reset visits
`OwnerReset.Replace.dropSaved` and `OwnerReset.Nested.enter` once,
selecting 1. Both tape arms skip these explicit policy visits.
Validation still checks membership, the dependency trace and premises.
No reduction in arbitrary Lean searches or kernel reductions is inferred.

Reopening the local proof reduces parent elaboration by 650,747 and
2,007,987 relative to declaration reuse alone. Against choices, the
reductions are 677,786 and 2,036,044 despite 886,229 and 562,951 extra
validation heartbeats. The getter elaboration costs in table order are
1,604,037 / 1,603,959 / 1,603,537 for Count and
1,154,848 / 1,154,740 / 1,154,399 for Reset. The two-command reductions
against declaration reuse are 651,247 and 2,008,436. These measurements
exclude the producer, module startup, imports, other declarations,
audits and separate replay. They establish neither a paired benefit
against ordinary Lake nor an end-to-end speedup.

## Focused use

Use the [probe prerequisites](probes.md) and the [retained node
export](retained.md). Keep `nodes`, `reopened` (with `MeasuredRecall`),
`support`, `current`, `reuse`, `receipts` and `proofs` as defined there.
Use absolute paths and the pinned installation. Place the project and
package modules on the Lake path. Use a new external directory `d`.
Only prerequisite modules may be visible there before the experiment.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
tools=verification/deterministic/choice
src=tests/framework/observation
proofpath="$(lake env printenv LEAN_PATH):$reopened:$support:$current/objects:$reuse/objects:$receipts:$proofs/objects"
mkdir "$d"
p=$d/producer
r=$d/reader
mkdir "$p" "$r" "$d/control" "$d/inspection"
export LEAN_PATH="$p:$proofpath"
lean -j1 -DElab.async=false -R "$src" -o "$p/OldGetter.olean" "$src/OldGetter.lean"
lean -j1 -DElab.async=false -R "$src" -o "$p/GetterExport.olean" "$src/GetterExport.lean" > "$p/export.log"
export LEAN_PATH="$r:$proofpath"
lean -j1 -DElab.async=false -R "$src" -o "$r/GetterData.olean" "$src/GetterData.lean"
for arm in declaration choices subproof
do
  for action in consumers audits
  do
    python3 -IB "$tools/observer.py" "$action" "$arm" "$p/export.log" "$nodes" "$d/$arm"
  done
done
python3 -IB "$tools/check_observer.py" "$p/export.log" "$nodes" \
  "$d/declaration" "$d/choices" "$d/subproof" --lean-path "$LEAN_PATH" > "$d/report.json"
python3 -IB "$tools/test_observer.py" "$p/export.log" "$nodes" \
  "$d/declaration" "$d/choices" "$d/subproof" --lean-path "$LEAN_PATH"
cp "$src/RejectGetter.lean" "$d/declaration"/getter*.dag.json "$d/control/"
lean -j1 -DElab.async=false -R "$d/control" -o "$d/control/RejectGetter.olean" "$d/control/RejectGetter.lean"
export LEAN_PATH="$d/inspection:$d/subproof:$LEAN_PATH"
lean -j1 -DElab.async=false -R tests/framework/proofdata -o "$d/inspection/Retained.olean" tests/framework/proofdata/Retained.lean
LEAN_PATH="$d/control:$LEAN_PATH:$p" leanchecker -v OldGetter GetterExport GetterData RejectGetter Retained
```

The [reader](check_observer.py) reconstructs the edits, checks costs
and the selected inputs and compares the recorded module results.
Use `--against "$d/report.json"` with the same arguments to compare a
saved report. This is a consistency check on trusted local records.
Each arm checks two consumers, two individual audits and the joint
audit with five replay acknowledgements. The separate `Retained` check
inspects the 10,048 and 46,255 byte proof applications inside the
changed parents and the actual sibling dependencies.
