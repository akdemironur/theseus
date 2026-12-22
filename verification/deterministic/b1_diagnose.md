# Checking a failed step and its continuation

The [inspection reader](b1_diagnose.py) follows one Lean tactic block
through a failed action, a successful action on the same open goal,
and the continuation. The [schedule](b1_coverage.md) assigns the three
observations to one command. The open metavariables and local variables
then belong to the same parent proof. Charge the command once.

## Selecting the same goal

| Public proof | Failing action | Successful action | Source position | Actions in all blocks |
|---|---:|---:|---|---:|
| [Award](../../tests/framework/Inspect.lean) | 0 | 1 | `examples/library/award.hpp:4:3` | 17 |
| [Erase](inspect-erase.md) | 15 | 16 | `tests/framework/erase.cpp:4:9` | 24 |
| [Move](inspect-guard.md) | 11 | 13 | `case.cpp:6:29` | 16 |
| [Pop](inspect-guard.md) | 12 | 15 | `case.cpp:9:22` | 18 |

Indices are zero-based within the first block. The two `case.cpp`
inputs come from [guarded move](../../tests/framework/guarded_move.cpp)
and [guarded pop](../../tests/framework/guarded_pop.cpp) in separate
directories. Move must link to 27, Pop to 39 and Erase to 17.
Award checks the open reference contract.

The reader derives paths and probe choices from the source. A goal
keeps its occurrence, parent, selected declaration, full local context
and target until an action commits. A successful probe leaves the goal
open. A committed action replaces the goal with its ordered children.
The printed residuals must match the entire remaining list. This
distinguishes two `loop.check` goals in Erase and even equal siblings
in Award. The reader checks the proof head against the reported constants.
The trusted supervisor still needs to bind the transcript to the compiler
and kernel checks.

## Development evidence

The decoder consumed the existing public action transcripts from 13
blocks, including 31 failed actions. For the two guards, four new
modules split the reference links and dependency audits by role. All
four elaborated and passed named Lean kernel checking with prepared
imports. Their output matched the corresponding part of the joint
audit. Eight edits per case to the recorded actions were rejected.
The seven control categories are distributed across cases. See
`controls` for the exact set for each case. This experiment covers the
reported tactic actions. It does not measure internal search steps.

```sh
v=verification/deterministic
for suite in diagnose coverage barrier_review resolver resolver_public
do
  python3 -IB -W error "$v/test_b1_$suite.py" -v || exit 1
done
```

These tests use synthetic traces, clocks or commands. The four plans
reserve 46 stages including 25 local compiles. Known local source
charges are 14,329 gross and 11,676 distinct tokens before the three
generated translations, C++ and SDK costs. A measured comparison needs
authenticated preparation, stage logs, closures and replay receipts.
The [blinded application pairs](b1_apps.md) are a separate experiment.
