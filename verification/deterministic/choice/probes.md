# Rebuilding the changed parents

Use the [local receipts](../pair/receipts.md) and their [maintenance
check](../maintenance/README.md). Set `current` to the latter's output,
`reuse` and `proofs` to the original prerequisite directories, and
`receipts` to the directory with `tests/framework/AuditParts.olean`.
Build the [choice modules](README.md) in the local Theseus installation.
Choose two new external paths `support` and `results`. Run from the
project root with the pinned tools.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
mkdir "$support" "$results"
src=tests/framework/choice
tools=verification/deterministic/choice
export LEAN_PATH="$support:$current/objects:$reuse/objects:$receipts:$proofs/objects"
for m in CommandCost Measured; do
  lake env lean -j1 -DElab.async=false -R "$src" -o "$support/$m.olean" "$src/$m.lean"
done
for args in "Reset resolve" "Reset reuse" "Count reuse" "Count resolve"; do
  set -- $args
  lake env python3 -I -B "$tools/probe.py" "$1" "$2" "$results/$1-$2-01"
done
python3 -I -B "$tools/check.py" "$results" --lean-path "$(lake env printenv LEAN_PATH)"
```

[probe.py](probe.py) keeps one proof boundary per changed parent. It
reads the receipt consumers and turns the original `external` and
`accepted` declarations into terms in the parent. The statement now
contains the independently pinned instruction list. The original
local implication, its current matching obligations, the changed
sibling and the observer keep the same source in both arms. A separate
module checks the precise types and dependencies and excludes the
earlier parent and original branch rule. Candidate ordinals alone
cannot discharge the obligation.

* `resolve` scans each competing rule by [the typed selection
  algorithm](../../../Theseus/Framework/ChoiceTrace.lean) inside the parent.
* `reuse` reads the recorded version and profile from a local JSON
  file. The proof of `Plan.Accepted` checks membership and exact tape
  consumption. Both arms elaborate the old local implication in full.
* The independent observer is measured in the same module. It does not
  use the changed parent. The top-level occurrence definition is outside
  these two measured commands.

## Observed work

The columns below sum both theorem commands per case. All heartbeat
values are raw. Validation and receipt reading are included in elaboration.
The kernel column measures checked declaration installation. It includes
all five auxiliary declarations for the reset parent. See the [accounting
boundaries](command-cost.md) and inspect the individual elapsed intervals
and kernel labels in each `checked.json`.

| Case | Decision | Explicit visits | Search | Validation | Receipt read | Checking | Elaboration | Raw |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | Resolve | 6 | 398119 | 176200 | 0 | 1596797 | 13363569 | 15358485 |
| Count | Reuse | 0 | 0 | 206480 | 1666 | 1601079 | 13390653 | 14991732 |
| Reset | Resolve | 2 | 932324 | 1168333 | 0 | 1564425 | 9601485 | 12098234 |
| Reset | Reuse | 0 | 0 | 1202091 | 1604 | 1568459 | 9629517 | 11197976 |

The explicit rule scans disappeared. Elaboration rose by 27,084 and
28,032 heartbeats. In each case the increased validation interval alone
exceeds the increase in the enclosing elaboration counter. The loaded
profile is literal data where the resolver can refer to a named profile.
Both versions still prove the retained implication from its tactics.
These observations motivate testing the local implication separately.
They give no basis for promoting ordinal replay. The experiment has
one observation per configuration and no whole-module savings verdict.
It counts the explicit ranked alternatives only. Reductions inside
reflexivity proofs and ordinary Lean tactic search are outside this
candidate counter.
