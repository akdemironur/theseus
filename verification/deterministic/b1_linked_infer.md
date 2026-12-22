# Measuring one linked proof at a time

[The controller](b1_linked_infer.py) exposes 48 independent commands
for the public `infer` comparison. These cover all eight arms at each
of six [caller sites](b1_links.md). The checksum command requires the
[documented caller access change](b1_links.md#three-more-executable-callers). The [numeric comparison](b1_infer.md) retains all
thirty `candidate` keys. Its optional numeric-only projections never
bind one of these 48 commands.

## What each command proves

The matrix supplies the arm and case. The projector checks the source
digest and copies a single method and its caller into `NumericInput`.
For multi-method sources it keeps the header and common hand
wrapper and requires an exact roster of declarations before selecting
the method. The window comparison includes its selected prefix law in the
measured source. The physical route uses the independent physical call.
The downstream `NumericCheck` tests the public types and the exact
installation of that method in the existing caller, then joins it to
an independent witness. Every reversal reaches 42 and every erase
reaches 17. Each window search reaches 2. The stride, series and
checksum callers return 22, 74 and 34 respectively.

The numeric alternatives and their residuals are the same for all six sites.

| Choice | Supplied part | Observed open conditions before repair per site |
| --- | --- | ---: |
| Explicit | Arithmetic and descent | No search |
| Templates | Direct template | No search |
| Mathematical | Physical and helper facts | 0 |
| Physical | Effect table and local laws | 0 |
| With lemma | Search basis and rewrite laws | 0 |
| No rank | Manual decrease | 1 |
| No invariant | Manual cap laws | 2 |
| No fields | Manual field laws | 2 |

The reader checks the complete residuals and their theorem owner.
The helper arms also check the generalized term, rejected candidates,
unused candidates and rewrite trace. On erase, candidate 1 succeeded
after 0 failed. On reversal, candidate 3 succeeded with 0, 1, 2 and 4
discarded and 5 unused. The measured search used 158,248 and 1,251,342
raw heartbeats respectively. Window search rejected 0 and proved the
history equation with 1, using 173,991 raw heartbeats. The new stride and series
induction searches used 176,863 and 175,751 heartbeats. The list split
used 1,266,898. The term audit requires the selected
helper on the proof path. Imported modules still contain earlier proofs,
whose dependencies are forbidden on the measured path.

Physical erase projects `ReturnedCells` and `ReturnedAudit` with only
the first imports changed. This ties the frame checks to this arm's
returned memory. The measured module contains a private tactic macro.
Its audit enumerates the mathematical declarations. Other arms also
inspect the entire measured module with `checkModules`. The checked
theorem, weakened public body and caller are separate in this arm.

## Costs and replay

The 48 selected input files cost 7,235 lexical tokens. The 48
downstream audits add 79,093. The two extra physical erase checks add
2,232. The controller and tests cost 16,123 and 5,957. The projected
dependency and tool union covers 504 files. Full pricing separates the
retained projection sources, visible support, local prerequisites, later
controls, C++ inputs, generated proofs, translations and tool files.
Shared source already present in a projection must not count again as
active archive text.

The 34 erase and reversal projections compiled on their first attempt under Lean 4.37.1
with one thread, `-j1 -DElab.async=false`, a 235-second command limit
and 12,500,000 KiB address space. The recorded commands used prepared
public prerequisites. The sixteen measured files took 8.44 seconds
in total, their downstream audits 46.21 and the extra checks 2.89.
Sixteen separate named checks acknowledged all 34 objects in 58.13
seconds. These development sums exclude support preparation, native
translation and supervisor costs.

All sixteen window projections passed on their first elaboration.
The eight inputs took 3.65 seconds in total and the audits 35.31.
Eight named checks acknowledged the sixteen modules in 14.01 seconds.
An intervening scheduling change required a new input inventory after
the first arm. The projected Lean text and import graphs were unchanged.
The other three sites each added eight independent input and audit
pairs. The linked reader reproduced all 48 new sources, checked every
residual and matched every named kernel acknowledgment. Each row
uses the same command limits and prepared dependencies as above.

| Site | Input tokens | Audit tokens | Input seconds | Audit seconds | Named checks in seconds |
|---|---:|---:|---:|---:|---:|
| Stride | 1,401 | 13,518 | 3.77 | 28.17 | 29.06 |
| Series | 1,377 | 14,968 | 3.87 | 31.77 | 29.81 |
| Checksum | 827 | 15,588 | 3.87 | 41.79 | 29.56 |

For checksum the reader verifies the separate import directory and its
complete contents. It charges the altered header's extra tokens and the
translation, binds both write and read to the caller directory and keeps
the original library provenance in the main graph. The caller translation
fails the original header digest check. A coincident logical filename
cannot hide the visibility change. No comparative speed conclusion follows
from these development measurements.

To inspect the projected sources with no child processes, run in the
repository root.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_linked_infer.py" -v
python3 -IB -W error "$v/test_b1_resolver_public.py" -v
python3 -IB - <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, "verification/deterministic")
import b1_linked_infer as b
slots = b.base_slots(b.cov.policies()[1])
slot, = [s for s in slots.values() if (s["case"], s["arm"]) == ("erase", "physical")]
data, plan = b.design(Path.cwd(), slot)
print(data["NumericInput"])
print([m for m in plan["order"] if m in data])
PY
```

For a focused proof check, place the texts from `data` in an external
directory with one `.lean` file per flat module. Use the matching
[public prerequisites](b1_links.md#reproduce-the-source-selection).
Compile and check the selected modules in the printed order. For the
example above the named command is
`leanchecker -v NumericInput LinkedCells LinkedResult NumericCheck`.

The [resolver](b1_resolver.md) checks all selected commands and 47
ordering edges. The supervisor authenticates the review, environment,
clock and callback before `produce`. An independent reader reconstructs
the recipe and checks the authenticated stamp against the retained
inputs, outputs, logs and stage times. That end-to-end supervised
measurement remains open. A projection alone earns no acceptance or
automatic-body credit.
