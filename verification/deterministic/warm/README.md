# Reusing the miss and null proofs in warm Lake modules

This development experiment builds two Lean modules over the existing
translations of the [Count and Reset edits](../pair/edits.md). Each
module contains a changing parent and an independent getter. Two copies
start with the same 1,237 files. Lake reuses the common `EditInputs`
object and compiles both edited modules in each copy.

* **Direct** runs the ordered rule selection and elaborates both proof
  scripts. There are no external proof files in this copy.
* **Subproof** validates the old decisions, applies the previous local
  proof at the current binders, checks the changed branch and reopens
  the getter at its new selection. All proposals come from the original
  modules in this experiment. The edited proofs still require the
  current lookup, premises, scope, lifetime and resource checks.

The [previous declaration comparison](../choice/observer.md) kept
getter reuse fixed. This comparison changes both the parent and the getter.

## Costs on the two edits

The [command counter](../choice/command-cost.md) measures raw Lean
heartbeats. Each row sums the parent and getter. Reading and validation
are included in elaboration. Search, elaboration and checking sum to
the raw total. Visits count explicit policy alternatives.

| Module | Arm | Visits | Search | Read | Validation | Elaboration | Checking | Raw |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Count | Direct | 6 | 398,119 | 0 | 176,200 | 13,363,569 | 1,596,797 | 15,358,485 |
| Count | Subproof | 0 | 0 | 41,983 | 1,095,086 | 12,665,739 | 1,602,494 | 14,268,233 |
| Reset | Direct | 2 | 932,324 | 0 | 1,168,333 | 9,601,485 | 1,564,425 | 12,098,234 |
| Reset | Subproof | 0 | 0 | 143,171 | 1,767,643 | 7,543,640 | 1,513,396 | 9,057,036 |

| Reduction in elaboration | Parent | Getter | Combined |
|---|---:|---:|---:|
| Count | 650,747 | 47,083 | 697,830 |
| Reset | 2,007,987 | 49,858 | 2,057,845 |

Count skips two scans of the test, comparison and advance choices.
The hit branch proves assignment using the new expression. Reset skips
the saved-pointer deletion and nested-entry policy scan. Its revised
nonnull branch captures the pointer, deletes through the new local
and spends the additional slot. The zero search entries apply only
to the measured policy. Validation and kernel checking still do work.

| Single-process elapsed seconds | Count | Reset | Both getters or common stage |
|---|---:|---:|---:|
| Original Lake proof modules | 1.239 | 1.238 | 0.236 for shared input |
| Proof export | 1.673 | 1.895 | 0.906 for both getters |
| Direct Lake modules | 2.040 | 1.840 | 5.853 for replay of five modules |
| Subproof Lake modules | 1.940 | 1.539 | 7.008 for replay of six modules |

The additional consumer audit and replay cost matters. Direct audits
before replay took 5.488 seconds. The subproof audits took 12.409
seconds including inspection of the stored applications and local proofs.
The common input closure queries took 3.742 seconds. The original
three-module replay took 1.448 seconds and the two statement comparisons
took 0.974 seconds. File copying, Python preparation and report generation
are outside those process intervals.

**Scope.** The application checks two proof commands per module once
on a shared host. The common dependency closure already contains both
versions of the public program definitions. Native translation, import
resolution, whole-module elaboration, all auxiliary commands and the
remaining independent comparisons have different accounting boundaries.
These observations establish neither paired medians nor a workflow
speedup. The local build and toolchain are trusted prerequisites.

## Evidence checks

1. [Source construction](sources.py) restores the original branches
   from the edited receipts and the published programs. The original
   getter contains a local abstraction over the selected method and
   field. It consumes the actual selection in that declaration.
2. [The driver](trial.py) stages the compiled import closure, including
   the interpreter signatures. The shared dependency contains the digest
   of this inventory. An imported module containing a previous consumer
   or producer result is ineligible. The two wrappers compile under
   the same names, with one thread and asynchronous elaboration disabled.
3. The [local exporter](../../../tests/framework/proofdata-export/Export.lean)
   checks the value used at argument eight of `Plan.Checked.exchange`.
   The generated reader specializes the owning module name. The exported
   Count and Reset terms occupy 10,048 and 46,256 bytes.
   [ExportGetter](ExportGetter.lean) checks the used lambda, its closed
   type and its serialization, rejecting a detached selection. The
   getter payloads occupy 3,056 and 3,565 bytes.
4. Each edited module includes the identities of all its external inputs
   in its own source. This covers files opened during elaboration that
   Lake cannot discover from the Lean imports. The checker compares their
   full contents, including the second copy of each local term used by
   the independent audit. A changed payload requires a changed module.
5. [The Lake reader](buildlog.py) requires a separate `Built` event for
   the named module. It checks the command and setup, trace, diagnostics,
   source positions and matching files. The [cost reader](metrics.py)
   checks interval nesting and rejects missing or crossed commands.
   [Review](review.py) also compares the baseline manifests, source
   bodies, exact public types, dependency audits and named kernel replies.
   The direct and reopened modules separately link the two-read client.
   The [consumer audit](../../../tests/framework/proofdata/Retained.lean)
   rejects substituting or ignoring the selected inner binding.

## Process costs

[The Linux monitor](jobcost.py) measures from just before process creation
through reaping with `wait4`. Each new command and status carries
`theseus.warm.process/1`. The status includes monotonic start and end,
UTC start, child PID, user and system microseconds, peak KiB and the
three host load averages in thousandths. The peak is the child resource
usage reported by Linux. It does not measure aggregate concurrent memory.
The watcher uses a PID file descriptor and ends the job's process group
at timeout. A late observation, even of exit zero, cannot pass the
240-second cap. Both streams and a failure status survive a timeout,
nonzero exit or failed launch.

The [whole-file reader](check_whole.py) and [body comparison](compare_whole.py)
check serial order and reject mixed process coverage within each stream.
The [six comparisons and two stock controls](whole.md#does-the-counter-change-the-proof)
require process counters for all new inspection jobs. Historical
development data retain elapsed time only. Consumers that
need resource counters must use `successful(command, status, measured=True)`.
The [controls](test_jobcost.py) exercise timing, reordered records,
process failures and missing or inconsistent counters on small children.

## Focused use

Use the installed project and the trusted objects in
[probe prerequisites](../choice/probes.md) and
[reopening support](../choice/retained.md). Set `r` to a directory
containing just the [GetterData](../../../tests/framework/observation/GetterData.lean)
reader compiled against that support. The support path must also resolve
`MaintenanceClient` and `tests.framework.AuditParts`. Use the pinned elan
toolchain on Linux and an unused external absolute path `work`.

~~~bash
set -eu
unset THESEUS_PROJECT LEAN_SRC_PATH LEAN_PATH
export LEAN_NUM_THREADS=1
tool=verification/deterministic/warm
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$r:$base:$reopened:$support:$current/objects:$reuse/objects:$receipts:$proofs/objects"
python3 -IB -W error "$tool/trial.py" "$work"
python3 -IB -W error "$tool/review.py" "$work" | cmp - "$work/report.json"
python3 -IB -W error "$tool/test_trial.py"
python3 -IB -W error "$tool/test_jobcost.py"
python3 -IB -W error "$tool/test_metrics.py"
python3 -IB -W error "$tool/test_buildlog.py" "$work"
~~~

The driver owns `original`, `direct` and `subproof` under `work`.
Each stage retains the invocation, status and both output streams.
The review command reads the retained local files without building
or replaying. The recorded development comparison used the same stages
in separate directories as they were implemented. Its initial support
probe exposed a missing interpreter signature. The first export received
a toolchain selection warning. Fixing the toolchain selection enabled
the export without changing the already compiled original proofs.
