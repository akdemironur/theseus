# Inspect and replay two guarded clients

The [move](../../tests/framework/plan/InspectGuardMove.lean) and
[pop](../../tests/framework/plan/InspectGuardPop.lean) proofs start from
`Automatic.Complete` under their public contracts. Each uses one
[inspection block](inspect.md) for the caller. The
[audit](../../tests/framework/plan/InspectGuardAudit.lean) installs the
existing implementations and compares all six open, installed and
`VerifiedMain` statement expressions with the [original clients](guarded.md).
The results are 27 and 39 respectively, with no exceptional return.

## Locate a right operand

Every right operand has the display label `guard.right`. The proof path
below is relative to `InspectGuard.Move.client` or `InspectGuard.Pop.client`.
The source path starts at the selected `main` body at function index 8
of the corresponding native import. Both imports use the file label
`case.cpp`. The two roots and program arguments remain distinct.

| Client | Source path | First point | Proof path | Local evidence | Effect |
|---|---|---|---|---|---|
| Move | `[2,0,1]` | 5:29 | `[0,0]` | `atFirst` | Skip get, zero slots |
| Move | `[3,0,1]` | 6:29 | `[1,0]` | `atSecond` | Observe the new owner, one slot |
| Pop | `[5,0,1]` | 8:20 | `[0,0]` | `atFirst` | Skip pop, zero slots |
| Pop | `[6,0,0,1]` | 9:22 | `[1,0]` | `atInner` | Consume the first node, write 39, two slots |
| Pop | `[6,0,1]` | 9:47 | `[2,0]` | `atOuter` | Skip the other list, zero slots |

The [test helper](../../tests/framework/plan/InspectGuard.lean) walks
at most 512 client steps. At each `Right` it runs the automatic rules
speculatively to infer the resulting ledger, value and charge needed
by later statements. It restores the proof state, unifies the settled
proposition and leaves the actual premise open. This setup duplicates
inference work. Within the captured frontier a replay targets one
pending premise without rerunning the caller or a sibling.

`selected` introduces an expression and its `Occurrence.At` binder.
`resolve` uses uniqueness of the selected native subtree. These binders
carry the source evidence in `locals`. The generic inspector's
`declaration` field stays empty for these adapters. The two JSON
reports contain 16 and 18 explicit attempts. In both, the wrong site
is the first failure at zero-based trial 1.

## Reading the controls

* Assigning a genuine skipped sibling while proving `Right.more` fails
  with `assigned another metavariable`. Suppressing the second child of
  the route constructor fails with `missing or foreign child`.
* Under `[1,0,0]`, removing the actual get or pop registration with the
  public contract still available gives `no matching operation rule`.
  With that rule restored, the route exposes both extraction and return.
  A probe at `[1,0,0,0,0]` drops the receiver or just the signed output
  cell via a proved weakening. It reports `cannot extract` with the
  reduced inventory. Zero pop search fuel gives `resource alternative limit 0`.
  The same original extraction succeeds after independently closing
  the return premise. These messages come from the trial tactics.
* A successful skip probe is rolled back. Applying the operation tactic
  to a `Right` goal ends the block with `expected an operation`. The
  remaining goal descriptions match their earlier snapshots. Named
  `cpp_replay` closes the move skip. Pop rejects the unsuffixed name,
  closes `guard.right.goal2` first, rejects its stale reuse and then
  closes `guard.right.goal1`.

The audit counts the direct short and executed cases, all five uses of
site uniqueness, three gets, one pop and the restorations. It excludes
earlier complete proofs and the deliberate weakenings from each result.
This is a public development check. It does not measure blinded diagnosis
or establish replay across source edits.

## Focused reproduction

Use the [guarded inputs](guarded.md#focused-reproduction) and compiled
[Probe](../../tests/framework/diagnostics/Probe.lean) and
[Site](../../tests/framework/diagnostics/Site.lean) under their
`tests.framework.diagnostics` names. Keep those two objects and
`tests.framework.KernelDeps` under the same support root. Set `inputs`
to the search path for those objects, `Program`, `GuardPopInput`,
`GuardMove`, `GuardPop` and the dependencies of `GuardLink`.
Use an empty absolute output directory and a built project.

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$inputs"
set -- InspectGuard InspectGuardMove InspectGuardPop InspectGuardAudit
for mod in "$@"
do
  lake env lean -j1 -DElab.async=false -R tests/framework/plan \
    -o "$out/$mod.olean" "tests/framework/plan/$mod.lean" > "$out/$mod.log"
done
lake env leanchecker -v "$@"
```

All four modules elaborated and received named replay acknowledgements.
The eight printed assumption inventories used only `propext`,
`Classical.choice` and `Quot.sound`. The prior imports are outside
this focused replay.
