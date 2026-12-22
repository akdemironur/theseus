# Measuring one linked proof at a time

[The controller](b1_linked_infer.py) exposes 24 independent commands
for the public `infer` comparison. These cover all eight arms at each
of three [caller sites](b1_links.md). The other three sites still need
complete links. The [numeric comparison](b1_infer.md) retains all
thirty `candidate` keys. Its optional numeric-only projections never
bind one of these 24 commands.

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
reaches 17. Each window search reaches 2.

The numeric alternatives and their residuals are the same for all three sites.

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
history equation with 1, using 173,991 raw heartbeats. The term audit requires the selected
helper on the proof path. Imported modules still contain earlier proofs,
whose dependencies are forbidden on the measured path.

Physical erase projects `ReturnedCells` and `ReturnedAudit` with only
the first imports changed. This ties the frame checks to this arm's
returned memory. The measured module contains a private tactic macro.
Its audit enumerates the mathematical declarations. Other arms also
inspect the entire measured module with `checkModules`. The checked
theorem, weakened public body and caller are separate in this arm.

## Costs and replay

The 24 selected input files cost 3,630 lexical tokens. The 24
downstream audits add 35,019. The two extra physical erase checks add
2,232. The controller and tests cost 11,114 and 3,891. The projected
dependency and tool union covers 451 files. Full pricing separates the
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
The controller reproduced the exact 50 projected sources across the
three sites. No comparative speed conclusion follows from these
development measurements.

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

The [resolver](b1_resolver.md) checks all selected commands and 23
ordering edges. The supervisor authenticates the review, environment,
clock and callback before `produce`. An independent reader reconstructs
the recipe and checks the authenticated stamp against the retained
inputs, outputs, logs and stage times. That end-to-end supervised
measurement remains open. A projection alone earns no acceptance or
automatic-body credit.
