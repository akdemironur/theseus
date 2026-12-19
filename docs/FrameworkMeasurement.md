# Measuring open proofs and clients

The [protocol](FrameworkProtocol.md) fixes the inputs and scoring. The
[inventory](FrameworkInventory.md) identifies each theorem, its domain,
sources, controls and attributed dependencies. Keep measurements outside
the source tree. The harness needs Python 3, GNU time and a built project
on Linux. Verification through the CLI and Lean is independent of it.

## Reproduce the launch counts and instrumentation pilot

Run from the checkout containing the harness. Set `THESEUS_PROJECT` to an
already built export of `8772193d19f1f150ca49e62bc7a63001c370762a`
using the [library build](LibraryReproduction.md). The harness never
needs Git in the export. Without this variable it uses the project
containing the harness. Pin the CLI before overlapping any builds.

```bash
set -euo pipefail
work=$(mktemp -d)
cp "$THESEUS_PROJECT/.lake/build/bin/theseus" "$work/theseus"
export THESEUS="$work/theseus"
python3 scripts/framework_measure.py effort > "$work/counts"
cmp verification/baseline-effort.json "$work/counts"
plan=verification/measurement-pilot.json
python3 scripts/framework_measure.py run "$plan" "$work/legacy" > "$work/run"
python3 scripts/framework_measure.py report "$plan" "$work/legacy" > "$work/report"
cmp "$work/run" "$work/report"
python3 tests/framework_measure.py --pilot "$work/legacy"
```

The short deterministic controls also run without a build or pilot using
`python3 tests/framework_measure.py`. The optional evidence check mutates
a private copy. It rejects a dropped row, false automatic credit, a missing
audit and a failed audit. It asks Lean to require a dependency on
`Queue.clientB` in the actual link of caller A and checks that this
specific dependency test fails.

## Launch comparison plan

The [legacy plan](../verification/measurement-legacy.json) covers all
27 task and target pairs. The proposed full timing run uses the same
built export and environment as the pilot. Use a new directory for each
measurement.

```bash
plan=verification/measurement-legacy.json
python3 scripts/framework_measure.py run "$plan" "$work/all" > "$work/all-run"
python3 scripts/framework_measure.py report "$plan" "$work/all" > "$work/all-report"
cmp "$work/all-run" "$work/all-report"
```

Each row specifies its frozen link task. Check every source in that row
by digest, including selections and any native primitive companions. The
native importer checks the selected programs and headers. The audit
requires the declared translation modules and dependencies on their
constants in the linked proof. Runtime companions supply native definitions
of modeled external primitives. They remain outside the translated code.

* Reference and Guard use the historical six-program
  [fixture module](../Theseus/Logic/Programs.lean). The meter also writes
  a native translation in the fresh trial directory, checks it read-only
  and requires Lean to prove definitional equality to the historical
  constant. Keep evidence at its original path for replaying the
  absolute filename in the freshness report.
* The Guard attempt and link share one source module. Its proof stage
  measures both. The audit checks the two theorems separately for
  declaring module and dependency requirements. Queue's segment-carrying
  contract links the two-worker FIFO. The ordinary contract links caller A.
* The original Mini complete callers use other operations. The separate
  [measurement fixture](../verification/MiniGrowthLink.lean) instantiates
  the full open copy-growth rule at the imported vector program with the
  existing `Mini.linked` certificate. This additional application checks a
  specialization and earns no caller or witness credit. Charge its source
  separately as a measurement adapter on both sides (11 lines, 46
  tokens here). The launch body denominator stays frozen.

Times include every declaration in the measured source modules. For
example, the Unique and Ring caller files each contain both open proofs.
Comparisons of these timings must retain that scope. The two Search
callers use one generic proof at two different source links. No standalone
per-theorem time is inferred from a file measurement.

## Effort

The [frozen report](../verification/baseline-effort.json) covers 9 body
and 12 caller tasks. The 27 task and theorem pairs name 26 distinct roots.
The two search callers share a proof but use different links. Within a
task, family and role, capability and role, or the combined set, take the
union of physical file lines before counting. The `exclusive` table
charges lines required by only that task in the entire matched set.
It estimates marginal work once all the other tasks exist. A stand-alone
task pays for its full closure. Never sum overlapping task totals.

| Launch category | Physical lines | Tokens |
| --- | ---: | ---: |
| Mechanical, including adapters | 22,073 | 394,892 |
| All authored, including mechanical | 24,176 | 429,293 |
| Generated terms | 30,229 | 321,150 |
| Shared infrastructure in scope | 9,876 | 130,806 |

These numbers measure the selected declaration spans and shared modules.
They exclude the separate legacy generator campaign. Count all lines of
each inclusive range, including intervening blank lines and comments.
For tokens remove comments and count each maximal Unicode word run and
each individual non-space punctuation or symbol. This counts the content
of quoted strings too. The scanner handles nested Lean and Rust block
comments, line comments, ordinary double-quoted strings and Python
comments. It is a lexical proxy. Review raw strings, unusual character
literals and macros separately before adding cases. A span with conflicting
attribution fails. Shared code cannot appear as a task charge. Count
application-specific generators, hints, adapters and side tables in the
task, even when they generate proofs. Only mechanical import output
and generic generation artifacts belong in `generated`.

The `effort` command supports `--baseline-source DIR --replacement FILE`
for later matched runs. The file contains `costs` keyed by every frozen
comparison ID with the same range format as `task.cost`, a `shared` list
and `files` with SHA-256 for every measured file in the replacement project.
Every ID needs charges. Report each task and each family by role. Use the
median family reduction in proof, adapter and hint tokens and a second
median for all authored categories. A zero baseline gives a null reduction.
This arithmetic alone gives no proof credit.

## Proof trials

Use the [pilot](../verification/measurement-pilot.json) as the plan format.
A full `comparison` plan must cover every task and target pair exactly
once. Use `pilot` for subsets and report the selected targets. Freeze
eligibility, normalized shape, provenance of the structure, native import
arguments, program, link and required dependencies. Each attempt records
its module, claim, input class, hints, required rules, forbidden proof
dependencies and import barrier. Order attempts chronologically. Preserve
every failed source version under its own module and run directory.
The directory must be new. Compare with the same plan, inventory, harness
and inputs when reading evidence. The report checks stage order, exit
status, logs, artifacts, audit text, completion marker and recomputed rows.
These checks detect inconsistent records. Rebuild for independent evidence.

The runner forces fresh elaboration of translation modules, open proof,
link and audit, including the repeat. It reuses the other built dependencies
through an overlay. Build them from matching sources first. The CLI checks
freshness read-only. The Lean audit reuses the traversal and axiom allowlist
from `tests/LogicDependencies.lean`, checks the actual declaring modules,
all local helpers, transitive required and forbidden names and the final
link to the named translation. A replacement must exclude its predecessor
modules from the open proof. Only the later audit imports the predecessors
for a kernel check against `type_of% (@original)`. If the types differ,
name a proved `adapter` in the link module that supplies the old type from
the audited claim. The audit excludes the old proofs from the candidate,
adapter and link dependency paths. Maintain the full project audits too.

Use `contract` for clients and `specifications` for bodies with the
[declared inputs](FrameworkProtocol.md). Strict automatic scoring requires
the first attempt, a dedicated module with the common invocation, no extra
hints, successful elaboration, source link and audit. `invariants` and
`lemmas` require explicit annotations. Report `interactive` and `legacy`
separately. Review the actual inputs and registrations in addition to
the conservative source scan. Each full task requires every target to
pass. A retry never rewrites the first result. Failed stages remain in the
report and cause a nonzero exit. Consult the stage log for residual goals.
Record refutations, witnesses and controls separately. An unclassified
failure carries no semantic conclusion.

## Pilot observations

On the launch export the single legacy caller
`Theseus.Library.Queue.ClientA.caller` passed with `verifiedA` and
`clientA`. Automatic credit was zero. The run used one Lean worker,
240 seconds per stage, launch options and the machine and pins from the
protocol. Other work was active. This checks instrumentation and supplies
no full-corpus speed comparison.

| Stage wall seconds | First after build | Fresh repeat |
| --- | ---: | ---: |
| Read-only imports | 1.080 | 1.130 |
| Translation elaboration | 0.529 | 0.530 |
| Open proof | 0.515 | 0.515 |
| Link | 2.368 | 2.369 |
| Dependency and type audit | 3.070 | 3.070 |
| Total measured stages | 7.562 | 7.612 |
| Peak KiB | 1,854,632 | 1,854,788 |

The first proof produced 106,432 bytes of olean. Lean reported 314 ms
for module loading, 9.32 ms of elaboration self time and 4.68 ms of type
checking. Profile categories omit work such as tactic execution from
elaboration self time. Keep full wall times and separate fresh kernel
replay. The stage files include profiler self times, output sizes and
hashes. Lean exports heartbeat traces above 100,000 raw units as
`proof.json` and `link.json`. They omit short events and contain nesting.
Avoid summing them as total proof cost.

An earlier instrumentation trial with textual traces at 10,000 raw
units took 165.98 seconds for the link and printed 475,924,194 bytes.
Exporting the trace as JSON at that same threshold took 2.76 seconds
in a focused diagnostic including Lake startup. Both elaborated the link.
The heavier rendering and resulting output motivated the JSON export and
higher threshold for the recorded pilot. Keep these diagnostics separate
from paired timings.

After adding the comparison plan, the same queue pilot passed at
8.212 and 8.263 seconds. Additional first and repeat pilots passed on
the Guard attempt at 5.094 and 5.043 seconds and Mini copy growth at
9.115 and 9.115 seconds. These are checks of the harness under load.

The first audit preflight using built dependencies checked 26 of 27
pairs. The draft plan requested `Client.finalPop` for the upstream
window. Isolating the roots in the combined launch dependency check
showed that [the generated history](../Theseus/Library/Ring/History.lean)
uses that rule. The [window proof](../Theseus/Library/Ring/WindowProof.lean)
uses `Window.checkEnds`, `Window.save` and `pushMany`. The corrected
per-root audit requires those dependencies and rejects `finalPop`.
The same window translation and corrected audit passed on replay. This
was a plan error. No C++ behavior or theorem changed. The preflight
provides no fresh proof timing.
