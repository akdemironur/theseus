# Scripted composition and assessment observations

These are correctness exercises, with solution text adapted from the public Stamp tutorial, mutable proof rules and the emitted mutable proof plan. The task author split out the representation, helper, provider and client, and supplied the exchange and three preservation theorems for the other application. The task tool elaborated their types, assembled applications and replayed the objects. The two applications were built with CMake and Clang 22 from external directories. No agent authored a blind solution during these tests.

## Reproduce

From the checkout, set `sdk` to the absolute prefix of the native installation.

```sh
python3 tests/terminal/tasks.py "$sdk"
python3 tests/terminal/audit.py "$sdk"
python3 verification/terminal/study/prepare.py check
```

Only the development harness uses Python. The [task](../../docs/Tasks.md) and [assessment](../../docs/ContractAudit.md) walkthroughs use public terminal commands. The [study kit](study/README.md) is evaluator-only.

## What the checks discriminate

* The detached Stamp client has a checked implication before any implementation proof exists. Its transitive open assumptions name all three required tasks. The provider checks while Store is outstanding. A wrong law for 7 fails exactly at the footprint update. Once complete, both arrival orders produce the same checked graph and generated Lean link. Fresh verification includes the exact result 42, the open caller, instantiated contract, typed link, adequacy and separate witness. Computing 6 as 5 + 1 invalidates the old source selection, then works with the identical caller proof after refresh and replay. Writing 7 fails the provider and blocks verification.
* Dutch flag rejects a dependency cycle, an unknown shared index, duplicate exclusive labels, an unrelated theorem, a hidden axiom and a missing red branch. Adding a redundant bound rejects the earlier red submission. Fresh work under the revised invariant closes all branches and the parent. At the red exchange, equal and distinct paths remain separate. Reading back the overwritten cell instead of restoring the temporary still permits all abstract permutation lemmas to check in isolation. Only the parent proof connects those lemmas to the actual stores. The altered parent fails.
* The zero-fill mutant passes its deliberately weak sorting contract. Adding permutation trips the target lock and the explicitly revised property leaves an open equality. A theorem of True in place of a domain witness is refused. Under a separate contradictory domain the call theorem is still provable. The assessment reports the checked `App.noInputs` result. A native sample corroborates data loss on [2,1]. The initial development assertion expected to see `Perm` in a residual, which Lean had simplified to list equality. The regression now checks for the actual replicated list.

[Task evidence](tasks.json) records native SDK identities, commands after the CMake build, outcomes, selected revisions and locks, one full task request and conditional response, an unresolved branch, and both final graphs. [Audit evidence](audit.json) extracts the checked judgments, command outcomes and adverse diagnostics. Generated paths and hashes vary in a fresh application. The first task run used the earlier SDK before the optional assessment, elaborated export descriptions and explicit after-store marker. That installation needed missing IR metadata added. Later runs use the corrected installer and refreshed public example files.

Each time is a single observation from a shared host. The two earlier task applications ran concurrently. The follow-up ran them sequentially. Other work on the host caused substantial memory contention, including a 69-second composition. A temporary filesystem quota prevented writing Proof.olean on the first follow-up flag check. The retry used the same application and lock after space was freed. Keep these samples out of latency and live-author comparisons. Independent replay includes cache-free builds, toolchain and source checks. The separate kernel measurement is only the leanchecker stage.
