# Scripted composition and assessment observations

These scripted checks use known solutions for Stamp and Dutch Flag.
Both applications build in separate CMake directories with Clang 22.
The Stamp proof splits the representation, helper, provider and client
into tasks. The Dutch Flag proof supplies an exchange law and three
preservation theorems. Theseus checks the task signatures, composes
the results and replays the proof objects.

## Reproduce

From the checkout, set `sdk` to the absolute prefix of the native installation.

```sh
python3 tests/terminal/tasks.py "$sdk"
python3 tests/terminal/audit.py "$sdk"
```

The [task](../../docs/Tasks.md) and [assessment](../../docs/ContractAudit.md) walkthroughs use public terminal commands.

## What the checks discriminate

* The detached Stamp client has a checked implication before any implementation proof exists. Its transitive open assumptions name all three required tasks. The provider checks while Store is outstanding. A wrong law for 7 fails exactly at the footprint update. Once complete, both arrival orders produce the same checked graph and generated Lean link. Fresh verification includes the exact result 42, the open caller, instantiated contract, typed link, adequacy and separate witness. Computing 6 as 5 + 1 invalidates the old source selection, then works with the identical caller proof after refresh and replay. Writing 7 fails the provider and blocks verification.
* Dutch flag rejects a dependency cycle, an unknown shared index, duplicate exclusive labels, an unrelated theorem, a hidden axiom and a missing red branch. Adding a redundant bound rejects the earlier red submission. Fresh work under the revised invariant closes all branches and the parent. At the red exchange, equal and distinct paths remain separate. Reading back the overwritten cell instead of restoring the temporary still permits all abstract permutation lemmas to check in isolation. Only the parent proof connects those lemmas to the actual stores. The altered parent fails.
* The zero-fill mutant passes its deliberately weak sorting contract. Adding permutation trips the target lock and the explicitly revised property leaves an open equality. A theorem of True in place of a domain witness is refused. Under a separate contradictory domain the call theorem is still provable. The assessment reports the checked `App.noInputs` result. A native sample corroborates data loss on [2,1].

[Task evidence](tasks.json) records native SDK identities, commands after the CMake build, outcomes, selected revisions and locks, one full task request and conditional response, an unresolved branch, and both final graphs. [Audit evidence](audit.json) extracts the checked judgments, command outcomes and adverse diagnostics. Generated paths and hashes vary in a fresh application.

Each timing is a single observation on a shared host. The two task
applications ran concurrently in the first trial and sequentially in the
second. Resource contention and a retried build limit comparisons between
runs. Replay time includes the clean build, toolchain and source checks.
Kernel time measures only the `leanchecker` stage.
