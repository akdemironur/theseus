# Measuring open proofs and clients

The [protocol](FrameworkProtocol.md) fixes the inputs and scoring. The
[inventory](FrameworkInventory.md) identifies each theorem, its domain,
sources, controls and attributed dependencies. Keep measurements outside
the source tree. The harness needs Python 3, GNU time and a built project
on Linux. Verification through the CLI and Lean is independent of it.

## Reproduce the launch counts and instrumentation pilot

Run from the checkout containing the harness. Set `THESEUS_PROJECT` to an
already built export of `509b0b64bfcbb5d89ede1c4fb648d653248736f8`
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
name a proved `adapter` and separate `adapter_module` supplying the old
type from the audited claim. Rebuild and profile it between the proof and
link stages. Include that module in the open import barrier. Check all
open helpers and require both the claim and the adapter in the actual link.

For migrations use `launch_link` and `launch_module` from the corresponding
legacy row. Keep the original frozen import recipe and exclusions. The
audit checks the new link against that old type, requires retained roles
or their measured replacements, and excludes the predecessor proofs from
the candidate, adapter and link dependency paths. Keep the project audits
as an independent check. In particular, require the project audit to
inspect framework-wide imports and other uncaptured dependencies too.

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

## Reference migration pilot

The [plan](../verification/measurement-reference.json) measures the
implementation and client in project revision
`bbc90396e85daff81e6302887de8142883946bc7`. Use the meter from the
revision introducing this plan. Later edits to the measured framework
will change the hashes. Use an export to replay the earlier measurement.

```bash
set -euo pipefail
work=$(mktemp -d)
export THESEUS_PROJECT="$work/project"
mkdir "$THESEUS_PROJECT"
git archive bbc90396e85daff81e6302887de8142883946bc7 | tar -x -C "$THESEUS_PROJECT"
(
  cd "$THESEUS_PROJECT"
  lake build theseus Theseus.Applications.IncrementLink \
    Theseus.Applications.ClientLinks Theseus.Logic.ReferenceLink
)
cp "$THESEUS_PROJECT/.lake/build/bin/theseus" "$work/theseus"
export THESEUS="$work/theseus"
plan=verification/measurement-reference.json
python3 scripts/framework_measure.py effort --pilot "$plan" > "$work/counts"
cmp verification/reference-effort.json "$work/counts"
python3 scripts/framework_measure.py run "$plan" "$work/new" > "$work/run"
python3 scripts/framework_measure.py report "$plan" "$work/new" > "$work/report"
cmp "$work/run" "$work/report"
python3 tests/framework_measure.py --reference "$work/new"
```

The [matched counts](../verification/reference-effort.json) cover **2 of
21 tasks and 3 of 27 theorem targets**. There is one source and one
family. All other comparison tasks remain in the full denominator. This
pilot gives no full-corpus reduction or automation rate.

| Target | First measured open invocation | Work to recover the launch judgment | Exact link |
| --- | --- | --- | --- |
| `reference_bump` | `increment` by `cpp_verify` | Handwritten binder adapter | New body with original caller |
| `bump_spec` | Interactive | Handwritten lifting proof using `Write.spec` | New body with original caller |
| `reference_client` | `referenceCaller` by `cpp_client` | Handwritten `BumpSpec` adapter | New caller with new body |

All three targets passed fresh and repeated elaboration. The two common
invocations closed their normalized claims without hints. Both needed
adapters. The frozen first-pass score is **zero automatic tasks**, two
completed tasks and no retries. These are first invocations in the pinned
measurement after development. Preserve the earlier development history
separately. Each recorded row identifies the claim and proof file digest.

Both link paths require `Linked.link`, the new `reference_bump` and the
new `bump_spec`. Each proves exactly the type of the launch
`reference_verified`. The measured caller link also requires the new
adapter. Its open proof cannot import either implementation. The launch
implementation is banned from both link paths. The controls change the
link type, misidentify the adapter module and forbid the actual linked
implementation. Each fails its intended check.

| Role | Measure | Launch lines / tokens | Replacement lines / tokens | Token reduction |
| --- | --- | ---: | ---: | ---: |
| Body | Mechanical | 70 / 1,261 | 10 / 155 | 87.71% |
| Body | All authored | 79 / 1,472 | 19 / 366 | 75.14% |
| Caller | Mechanical | 8 / 77 | 7 / 106 | −37.66% |
| Caller | All authored | 12 / 170 | 11 / 199 | −17.06% |

Count whole theorem declarations as in the frozen ranges. The new body
cost includes 41 tokens for the normalized proof and 114 for the two
adapter declarations. The caller costs 55 tokens for its normalized
theorem and 51 for the adapter. The adapter and an explicit quantified
contract outweigh the shorter caller script. Both sides retain the
original contract charges and the same 33 generated lines / 628 tokens.
Each link is separately two lines / 25 tokens. One historical link and
two replacement links are present. The unused `reference_spec` convenience
corollary is another line / 9 tokens outside the measured dependency
paths, as is the original `ref_spec`.

Shared code rises from 9,876 lines / 130,806 tokens to 10,537 lines /
138,269 tokens. Charge all framework modules in that revision, the
declaration data type and the 24 added or rewritten frontend import lines.
The 661 lines / 7,463 tokens are gross additions to the measured scope,
including changed lines in a file outside the launch shared list.

### Observed stage times

Wall seconds include native generation, freshness, equality inputs,
translation, proof, adapter when present, link and audit. First proof
and adapter columns give individual file wall times. The last column is
peak resident memory across the pair of runs.

| Arm | Target | First proof | First adapter | First total | Repeat total | Peak KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Launch | `reference_bump` | 0.665 | — | 4.957 | 4.957 | 1,830,060 |
| New | `reference_bump` | 0.665 | 0.565 | 6.876 | 7.379 | 1,834,220 |
| Launch | `bump_spec` | 0.565 | — | 5.207 | 5.158 | 1,830,096 |
| New | `bump_spec` | 0.515 | — | 6.065 | 5.559 | 1,834,264 |
| Launch | `reference_client` | 3.070 | — | 7.463 | 7.764 | 1,830,312 |
| New | `reference_client` | 0.916 | 0.515 | 7.827 | 8.582 | 1,848,484 |

Launch observations are from the full launch run with the meter at
`f9cd4a7`. The new pilot used an export with Lake-checked cached dependencies,
one worker, the protocol limits and overlapping external work. The new
audits do more checks. The new client link module also includes four
other links and five adequacy corollaries. The body adapter module is
elaborated in both body rows. Avoid summing these overlapping stages or
inferring a speedup. Repeating the legacy Queue pilot with the updated
meter passed in 7.813 and 7.712 seconds, including its negative controls
as a separate untimed check.

## Direct contract follow-up

The [second plan](../verification/measurement-direct.json) measures
`f430d1caeb338e484c33ec1969c4be7313522717`. It reruns exactly the same
two tasks and three targets. Keep the first pilot above, including its
caller regression. This is a subsequent revision on known examples,
outside the transfer set.

```bash
set -euo pipefail
work=$(mktemp -d)
export THESEUS_PROJECT="$work/project"
mkdir "$THESEUS_PROJECT"
git archive f430d1caeb338e484c33ec1969c4be7313522717 | tar -x -C "$THESEUS_PROJECT"
(
  cd "$THESEUS_PROJECT"
  lake build theseus Theseus.Applications.IncrementLink \
    Theseus.Applications.DirectLinks Theseus.Logic.ReferenceLink
)
cp "$THESEUS_PROJECT/.lake/build/bin/theseus" "$work/theseus"
export THESEUS="$work/theseus"
plan=verification/measurement-direct.json
python3 scripts/framework_measure.py effort --pilot "$plan" > "$work/counts"
cmp verification/direct-effort.json "$work/counts"
python3 scripts/framework_measure.py run "$plan" "$work/new" > "$work/run"
python3 scripts/framework_measure.py report "$plan" "$work/new" > "$work/report"
cmp "$work/run" "$work/report"
python3 tests/framework_measure.py --direct "$work/new"
```

All three fresh elaborations and their repeats passed. This round has
**one automatic task of two**. The body still uses both handwritten
adapters. The [direct caller](../Theseus/Applications/ReferenceDirect.lean)
takes `BumpSpec reference` and closes with `cpp_client`. Both the caller
and its link exclude the earlier application caller, its adapter and
the legacy implementation. The body trials still use the original open
caller for their independent link. All four link paths across the two
rounds recover the type of `Logic.reference_verified`.

| Caller work | Launch lines / tokens | First pilot | Direct follow-up | Reduction vs launch |
| --- | ---: | ---: | ---: | ---: |
| Mechanical | 8 / 77 | 7 / 106 | 3 / 27 | 64.94% |
| All authored | 12 / 170 | 11 / 199 | 7 / 120 | 29.41% |

The 80% caller target is missed on this family. The [matched report](../verification/direct-effort.json)
retains the body counts from the first pilot. All shared code in scope now
costs 11,621 lines / 152,725 tokens, including other framework additions
between revisions. Specifically, `Framework.Client` grew by 30 lines /
337 tokens and `Framework.Effect` adds 101 lines / 1,339 tokens. The
caller needs neither an example-specific registry nor a helper theorem.

| Target | First proof | First adapter | First total | Repeat total | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| `reference_bump` | 0.665 | 0.565 | 6.575 | 7.077 | 1,826,396 |
| `bump_spec` | 0.665 | — | 6.114 | 5.809 | 1,826,332 |
| `reference_client` | 0.916 | — | 5.960 | 6.011 | 1,829,828 |

Wall seconds use the same stage definitions, cached dependencies and
single-worker limits as the first pilot. External work was active. The
new link module contains three links and three safety corollaries.
Keep these development timings separate from clean full-corpus timings.

## Scaling measurements

Use the [deterministic stress driver](Stress.md) for the four development
series. Each row pairs a source and open proof with a separate link,
safety check, outcome witness, dependency checks and negative control.
The default deterministic suite runs the depth-two row and evidence
corruption tests. Full measurements are separate from that check.

## Comparing open statements

[Matched](../tests/framework/Matched.lean) checks both queue callers with
an arbitrary program and abstract representation, the generic list and
search signatures, and six closed links including reverse. This is the
only comparison stage that needs both sets of proofs. The queue scripts
accept the original entry equalities. The files
[ChecksA](../Theseus/Library/Queue/ChecksA.lean) and
[ChecksB](../Theseus/Library/Queue/ChecksB.lean) contain the unchanged
source parameters from the older clients. Charge those parameters as
application input. The native queue scripts read the program directly.

The [search entry facts](../Theseus/Library/Search/Entry.lean) are shared
between both revisions of the proof, including the original type and
value bounds. The list comparison uses the same source, declaration names,
arguments and observation as the first application. Each replacement link
requires the new body and its actual header or entry premises. The other
examples with changed sources have separate links.

## Full comparison against the frozen judgments

After building all proof modules with the deterministic checks, run the
following in the current project. Use a clean launch export for
`THESEUS_BASELINE`. The launch arm itself uses the launch project and CLI
as described above.

```bash
set -euo pipefail
unset THESEUS_PROJECT
work=$(mktemp -d)
export THESEUS_BASELINE=/path/to/launch
cp .lake/build/bin/theseus "$work/theseus"
export THESEUS="$work/theseus"
plan=verification/measurement-framework.json
python3 -B scripts/framework_measure.py run "$plan" "$work/new" > "$work/count"
python3 -B scripts/framework_measure.py report "$plan" "$work/new" > "$work/replay"
cmp "$work/count" "$work/replay"
```

The meter checks the original source set, every moved declaration and
the exact proof and header types. It checks any retained supporting
client outside the measured denominator separately and bans the prior
implementation from the replacement link. A supporting client cannot
be selected from a different family. The report checks the current
Lean sources, CLI and dependency pins against those used for the run.
Regenerate it before changing any of them.

[Effort, protocol sensitivity and development timings](FrameworkCosts.md)
include the first interrupted run, declared classes and comparisons
per family and task. [Scaling measurements](StressResults.md) vary
control depth, number of calls and live objects.

## Embedded guidance and measured stages

The [supplemental reader](../scripts/framework_overlay.py) takes a completed
cost directory and the two serial measurement directories. From the same
measured checkout, with the launch export still available, run

```sh
python3 -B scripts/framework_overlay.py "$cost" "$legacy" "$framework" \
  --launch "$THESEUS_BASELINE" > "$work/supplement.json"
python3 -B tests/framework_overlay_read.py
python3 -B tests/framework_overlay_read.py --evidence \
  "$cost" "$legacy" "$framework" "$THESEUS_BASELINE"
```

The final tables stage also writes `supplement.md`. This detail leaves
the primary charges, attempt classes and comparison denominator unchanged.
The two declared Queue hints are the original source checks. They occupy
18 lines and 258 tokens already charged as adapters. Reverse's loop state
and annotation add detail on 10 adapter lines and 84 tokens. Its invariant
and decrease account for another six lines and 87 tokens already charged
as invariants. Mini's copy frame and progress declarations account for
28 invariant lines and 433 tokens. These eight ranges are a selected
breakdown of the charged declarations. The report separately recomputes
every line in the frozen invariant category, taking the union when more
than one task uses a line. The breakdown overlaps this category. Neither
table measures successful invariant synthesis.

For each arm the reader checks the source hashes on that arm's revision,
including the shared Lean sources. The common measurement-only fixture
comes from the meter project. It rechecks each saved stage recipe,
log and artifact, compares the recorded peak with the original GNU time
file and recomputes each trial's total duration and maximum resident
memory. It reports the distributions of stage wall times, peak KiB,
artifact bytes and [sampled heartbeats](Stress.md). Heartbeat statistics
cover only the profiled elaboration scopes. Unsampled stages are excluded
from those statistics and their counts remain visible. Elaboration,
kernel checking and serialization share a process. Independent kernel
replays have separate evidence.
