# Inspect and replay the erase loop

[Erase](../../tests/framework/erase.cpp) decrements a count before storing
zero. The [inspected proof](../../tests/framework/planner/InspectErase.lean)
selects `_Z9clear_allPii` and position zero in its actual definition.
It proves the original `Buffer.Contract` for any slice of length at most
2147483647. The result is a slice of that length filled with zeros. The
charge is exactly two slots. The user supplies the [suffix model](../../Theseus/Framework/InvokePlan.lean)
with value zero, its laws, the next index and arithmetic reasoning.

## Replay one failing bound

Within the single [inspection block](inspect.md) rooted at
`Theseus.Tests.InspectErase.clearAll`, the following steps follow entry,
the loop rule and the nonempty iteration.

```lean
    | cpp_probe_at [0,0,5,0] => assumption
    | cpp_replay_at [0,0,5,0] => rw [Countdown.width]; omega
    | cpp_replay_at [0,0,5,1] => cpp_vc_next k
    | cpp_replay_at [0,0,5,1,4] => exact (suffix 0).step xs k bound
```

The failed assumption and the successful replay have identical schema 2
`before` records. The store spans the recorded positions `4:9` to `4:23`.
The bound is `k + 1 - 1 < ((suffix 0).image xs (k + 1)).length`. Here
`bound` supplies `k + 1 ≤ xs.length`. The full telescope includes the
input, length equality, domain and room hypotheses and the active guard.
The sibling preservation goal remains open after the bound closes. The
next witness generates five conditions. Replaying only the footprint
leaves preservation, descent, locals, cost and the original loop exit.
`cpp_vc_auto` and an explicit exit proof finish the same contract.

The provider report has 19 trials. An unsupported store tactic is the
first failure. A loop anchored at `clear_one` fails, as does retaining
only one of the seven children of a valid loop step. A test sets the
presentation route of initiation and cost to `loop.check`, preserving
the two types and phases. A trial assigning the cost sibling from
initiation is rejected. `Eq.refl 2` fails on initiation, succeeds as a
probe on cost, then closes only cost. A separate `fail_if_success`
checks reuse of the stale root after entry.

## Open clients and installation

[InspectEraseCaller](../../tests/framework/planner/InspectEraseCaller.lean)
imports the selected program and framework without the provider. The
`caller` theorem proves `VerifiedMain` from the public contract. Removing
that hypothesis or adding a second one reports missing or ambiguous
lookup at `erase.cpp:10:5`. With the original context, `cpp_buffer_call`
commits once and exposes all eleven children, including the two argument
values. Ordinary buffer steps solve these together. This lookup relies on
the local contract and source call key. Its inspector declaration field is
empty. The producer obtains typed selection evidence from `Buffer.implement`.

The separate `middle` rule takes the same split contents as main and
arbitrary address, generation and memory. It assumes the argument
evaluations, live range and room. With `theseus.spatialAttempts` set
to zero, `cpp_reserve` reports exhaustion on the `Take` premise of
`Take.rule`. The default budget closes the same premise. The two end
cells keep 8 and 9 across the call and the three middle cells become
zero. The actual main proof independently establishes its range and
arguments using the existing client rules.

[InspectEraseAudit](../../tests/framework/planner/InspectEraseAudit.lean)
compares both contract types to [Erase.clearAll](../../tests/framework/ConditionsLoop.lean)
by definitional equality. It checks transitive dependencies for the
producer, both consumers and the installed proof. The installed client
returns exactly 17 with no exceptional result.

## Focused commands

Use the installed framework and an object path containing `Program`,
`ConditionsLoop` and `tests.framework.KernelDeps`. The native module must
be named `Program` with declaration `Erase.program`. The corresponding
import command is
`.lake/build/bin/theseus import tests/framework/erase.cpp "$generated/Program.lean" --name Erase.program --write`.
Here `generated` is the source directory. Omit `--write` for readback.
The development check reused those inputs.
Set `inputs` to the dependency path and `out` to an empty directory.

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$inputs"
for mod in InspectErase InspectEraseCaller InspectEraseAudit
do
  lake env lean -j1 -R tests/framework/planner -o "$out/$mod.olean" \
    "tests/framework/planner/$mod.lean" > "$out/$mod.log"
done
lake env leanchecker -v InspectErase InspectEraseCaller InspectEraseAudit
```

These three modules elaborated and passed named replay. The printed
axioms were `propext`, `Classical.choice` and `Quot.sound`. The three
reports contain 24 explicit attempts. The bound replay runs in its
original proof state. The JSON carries observations only. This focused
public check does not establish replay across edits, coverage of hidden
solver attempts, blinded diagnosis or aggregate acceptance.
