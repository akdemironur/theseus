# One public development check by phase

[phases.py](phases.py) selects a single public job from the repository
root. Use Python 3.11 or later. The following commands inspect source or
test the routing protocol. They do not compile Lean or launch workers.

```bash
dev=verification/deterministic/development
python3 -IB "$dev/phases.py" plan
python3 -IB "$dev/phases.py" plan 3
python3 -IB "$dev/phases.py" details 3 agreement --fresh
python3 -IB "$dev/phases.py" details 3 manual
python3 -IB "$dev/phases.py" details 3 explicit
python3 -IB "$dev/phases.py" details 4 growth-traversal
python3 -IB "$dev/phases.py" details 4 growth-combinations
python3 -IB "$dev/phases.py" details 4 partial-combinations
python3 -IB "$dev/phases.py" details 5 scalar-infer
python3 -IB "$dev/phases.py" details 5 mutable-vc
python3 -IB "$dev/phases.py" details 8 clients
python3 -IB "$dev/phases.py" details 10 equal
python3 -IB "$dev/phases.py" details 10 bookkeeping
python3 -IB "$dev/phases.py" details 10 release-frame
python3 -IB "$dev/phases.py" details 12 finite-open
python3 -IB -W error "$dev/test_phases.py"
python3 -IB -W error "$dev/test_open_stack.py"
```

The fourteen phases list 227 jobs, related checks in other phases and unassigned
[policy rows](../matrix/README.md). A row next to a job means that the job
exercises part of its subject. Every row remains open for acceptance. A
cross-reference points to the original job and adds no trial. The mapping
uses the row's phase, independent of its start and due dates. There is no
cumulative checkpoint, predecessor, transfer, timing or release mode.

## Isolated source jobs

A `driverRoot` uses the [existing development driver](README.md), including
its staged support, exact scope, journal, replay and independent receipt
checks. Use the built project, native Theseus executable, Clang 22, pinned
Lean toolchain, Lake packages and original Lake object traces. The
`details` output lists every module, source pin and command template.
Choose a new absolute path outside the checkout on a persistent volume.
Use the identical phase, job and path for `resume` or `check`.

```bash
python3 -IB "$dev/phases.py" call 3 partial-source
python3 -IB "$dev/phases.py" run 3 joint "$out"
python3 -IB "$dev/phases.py" check 3 joint "$out"
```

The partial source job checks the tracked translation read-only. Run it
before `joint`, `separate`, `manual`, `explicit`, `physical`, `agreement` and
`partial-combinations` and `physical-scan`. Their plans also bind its header digest. `scan`
and `drain` have separate open roots.
[Agreement](../agreement.md) builds the three operations, independent
passes, ablations, physical proofs and all 20 inputs named by JointAudit.
[Manual](../../../tests/framework/partial/Manual.lean) applies the original
`Plan.run` with handwritten prices and ownership to the three open targets
in [Separate](../separate.md).
[Explicit](../../../tests/framework/partial/Explicit.lean) supplies both
derivations to the new constructor. The two jobs use distinct roots and
reject imports from the other arm.

Phase 2 `matching` checks the [four routes](../matching/README.md)
on each of the queue and move-only owner examples. It adds one phase
command outside the fixed panel. The driver checks the exact two
extraction trees, leftovers, 48 assumption reports and 30 type matches
when compiling and when reading the result.

In phase 4, `growth-traversal` checks two copy proofs and the additional
price and ticket judgment. The [four combinations](../interaction.md)
run under `growth-combinations` for the linked MiniVector and
`partial-combinations` for the list. The growth client can use the
existing wrapper template. The import check keeps the execution witness
out of the universal link, even through intermediate modules.

Phase 6 also reads 19 completed [stress receipts](../stress/scaling.md) from
existing sample directories. Use a catalog file, the matching sample
directory and its support directory, all with absolute paths.

```sh
python3 -IB "$dev/phases.py" call 6 calls-2 "$catalog" "$sample" "$support"
```

Use the same argument order for `calls`, `live` and `branches` suffixed
with `-1`, `-2`, `-4`, `-8` or `-16`, and `prefix` through `-8`.
Only `prefix-1` requests the eager arm. `prefix-16-timeout` reads the
recorded proof cutoff with the same argument order. It cannot certify a
completed run and takes no pair or review suffix.

Phase 8 `clients` builds the [first-match links](../../../tests/framework/algorithms/SeekClientLink.lean)
for the pointer, cursor and guarded callers. SeekClientAudit joins the
new universal results to separate reachability proofs. Only
[SeekClientCompare](../../../tests/framework/algorithms/SeekClientCompare.lean)
imports the earlier results to compare the contract and nine client
endpoints. The selector checks imports and build order. The Lean
applications check proof dependencies. Use `seek` separately for the
schema and its controls. The `count` job takes its native import directly
from the A recipe in [the pair generator](../pair/README.md). Its
[enclosing invocation](../count.md#one-invocation-through-all-four-calls)
checks all four calls, their shared storage and cleanup under the same root.

The [equal return check](../../../tests/framework/protocol/ProtocolEqualAudit.lean)
in phase 10 builds ProtocolReturns and the open ProtocolEqual proof before
ProtocolWitness. ProtocolEqualLink tests two equal payloads on one FIFO
path and rejects reuse of the key. The `bookkeeping` job checks
[schedule recovery, prefix and protected traces](../protocol-comparison.md)
with the public proofs separated from their scheduler witnesses.

Four additional source jobs each end at a distinct audit module.
The shared registration checks the source paths and direct imports. It
also excludes selected indirect dependencies before compilation. The
driver checks actual object imports and replays each local module by name.
The Lean audits check dependencies inside the proof terms.

| Phase | Job | Scope |
| --- | --- | --- |
| 2 | `queue-endpoint` | For both linked programs the prepared invocation stream has exactly the normal result 9. The proof and independent paths start at the same lexical cut, outside the imported main entry. |
| 6 | `residual-queue` | Eight Queue control rows through push, pop and both callers. The shared selector module also needs the native EraseInput translation. |
| 7 | `checksum-edges` | Direct, replayed and dispatched arithmetic under the same checksum invocation, each with fixed and generated invariant evidence. Phase 5 references this same job. |
| 10 | `commit-ledger` | [Commitments and nine live cuts](../protocol-commits.md) with the generic decoder checked separately from its applications. |

These commands print pinned source inventories, without running Lean.

```bash
python3 -IB "$dev/phases.py" call 4 interaction-costs
python3 -IB "$dev/phases.py" call 8 route-costs
python3 -IB "$dev/phases.py" call 10 protocol-costs
python3 -IB "$dev/phases.py" call 11 public-spans
python3 -IB "$dev/phases.py" call 11 public-spans-controls
```

The [public span reader](../applications/costs/spans.md) covers the
eleven examples. It separates the evidence files from the larger set
of assigned inputs. The controls check source partitions, attribution,
overlap and the reconciliation with the project meter.

For the original eight public cases use either the phase command or the
original single-case command on the same source revision. Other roots are
registered only for their selected invocation. Adding a Python source to
this directory changes the driver's content revision. Preserve earlier
indices with their original source. Request `--fresh` on both run and check
to require a separate fresh root replay.

The following source jobs compare proofs under the same hypotheses.

* Phase 1 `moved` binds the [two Award returns](../inspect-move.md) to
  different translations and keeps the user label fixed. It checks the
  original header stamp and generates the moved header with declarations.
* Phase 5 `scalar-infer` selects [six automatic proofs](../../../tests/framework/scalar-auto/README.md).
  The job checks 28 modules in order, including seventeen shared modules,
  three syntax-only translations, three proof modules, four audit helpers
  and the final audit. Its scoped registration restores the original erase input when
  it exits. The manual contracts, flow controls and exact emitted scripts
  have a separate `verify-auto.sh` check. The [generated caller property](../../../fuzz/deterministic/readonly.md)
  stays opt-in.
* Phase 5 `mutable-vc` selects [six mutable array proofs](../../../tests/framework/mutable/AuditMutable.lean).
  Phase 7 links to this same job for the pure obligations. The user supplies
  the invariant and decreasing measure. Ten shared modules, three syntax-only
  programs, six proofs, four helpers and the audit give 24 named modules.
  Planning checks the ordered `inference.sha256`, `imports.sha256` and
  `commands.sha256` inventories, including the tracked translation examples.
  The driver generates and reads back separate translations of `flag.cpp`,
  `transfer.cpp` and `frame.cpp` and builds against those. The consumer,
  bridge, emitted scripts and negative controls remain separate.
* Phase 5 `discovery` runs [contract-only inference](../../../tests/framework/discovery/README.md).
  Use `python3 -IB "$dev/phases.py" call 5 discovery "$new"` with an
  unused absolute path outside the checkout. The script checks published
  declarations, distinct provider imports, failed obligations and named
  replays, then measures emitted scripts. Phase 7 references the same
  command. Regression outcomes are separate from first observations.
* Phase 5 `scalar-discovery` checks [nine read-only contracts](../../../tests/framework/discovery/strong/README.md)
  with the caller frame. `region-discovery` checks [seven writable arrays](../../../tests/framework/discovery/regions/README.md)
  with inferred facts about cell movement. Each takes its own unused
  absolute output path. Phase 7 points to the same two proof jobs.
  Pass an existing result directory to the corresponding cost command
  to check the pinned sources and read the emitted Lean traces offline.
  The cost commands measure source and proof text only. They can
  read traces before the audit finishes. Require a successful proof
  command to claim verification.

  ```sh
  python3 -IB "$dev/phases.py" call 5 scalar-discovery "$scalar"
  python3 -IB "$dev/phases.py" call 5 scalar-discovery-cost "$scalar"
  python3 -IB "$dev/phases.py" call 5 region-discovery "$regions"
  python3 -IB "$dev/phases.py" call 5 region-discovery-cost "$regions"
  ```
* Phase 5 `auxiliary-binary` uses [one synthesized law](../auxiliary.md#a-binary-helper-with-two-uses)
  for termination and for coverage of both source reads in a tree walk.
* Phase 5 `chain-compare` builds the [three relinking proofs](../chain-compare.md)
  with the same imported law and checks both applications.
* Phase 5 `physical-scan` checks the [joint numeric and physical proof](../physical-synthesis.md).
  The reference calls enter after the reconstructed invocation.

* Phase 2 `direct-adapters` supplies [individual methods](../view-cost/direct.md)
  to both existing clients of each shape.
* Phase 3 `interleaved` checks both native stamps for [ordinary and destructor clear](../../../tests/framework/joint/README.md).
  It separates the open call, installation and exact-result witnesses.
* Phase 4 `active-cut` checks [the point inside the destructor](../../../tests/framework/lifetime/ActiveCut.md).
  `active-frame` carries [an arbitrary caller frame](../../../tests/framework/lifetime/ActiveFrame.md)
  from that point to the second write and the handler.
* Phase 7 `checksum-linear` compares [the same two signed assignments](../dispatch.md#checked-checksum-arithmetic)
  under the recurrence, dispatcher and linear checker. It includes six
  missing-row controls, a stale expression and a checked overflow.
* Phase 7 `linked-room` checks [the signed capacity proof](../../../tests/framework/pure/linked-room.md)
  through the list reversal and public caller.
* Phase 5 `owned-progress` needs the same header as `physical-scan`.
  [Templates](../templates.md), [removal](../inference-removal.md) and
  [erase](../erase-helper.md) use `templates`, `remove-inference` and `erase-helper`.
* Phases 6 and 11 compare the last admitted depth with the first excess
  in `normalize-budget` and `invoke-depth`. Phase 10 `release-frame`
  compares [intact and missing tickets](../protocol-frame.md) and checks
  [all complete public histories](../protocol-realize.md). The generic proof
  precedes the concrete links. Earlier scheduler witnesses are excluded.
* Phase 11 `spec-ownership` checks the [UniqueInt entry](../spec-audit/ownership.md)
  before exposing its witness. Phase 12 `finite-outcome` keeps the
  [outcome rule](../../../tests/framework/finite-automatic/README.md)
  separate from the original client controls.

### Run the current finite-open regression

The Phase 12 [`finite-open` job](../../../tests/framework/finite-open/README.md)
uses the same two native imports as `finite`. Its `project-OpenEntry`
stage runs the Lean emitter against the program and copies its entire
output into a new translation only if it matches the reviewed digest.

```bash
dev=verification/deterministic/development
out="$(cd "$(mktemp -d)" && pwd -P)/finite-open"
python3 -IB -W error "$dev/phases.py" run 12 finite-open "$out" --fresh
python3 -IB -W error "$dev/phases.py" check 12 finite-open "$out" --fresh
```

The [regression inventory](finite-open.sha256) fixes the example C++ and
Lean files, the [expected provider log](../../../tests/framework/finite-rows/provider.txt)
and the three generated Lean modules. The expected log records the 36
transitions of the independent stack model and eight negative controls.
The checker follows the nine calls in `client.cpp` through that table.
For comparisons across runs only, the two native translations normalize
the Clang 22 version comment on line four. The entry must match byte for
byte. Each run records the full translation hashes and binds all current
shared Lean sources, tools and supporting objects to its own manifest.
Changing shared code requires a new run.

The [original measurements](../finite-cost/README.md) keep their own
source and compiler pins. Use checkout `e874690` and the original toolchain
for the `finite-cost` and `open-cost` jobs, their controls and the
[hidden representation measurement](../finite-cost/hidden.md). The
development regression does not load those readers or inventories.

Inspect `objectRoots` in `details`. The worker paths in `environment.json`
are specific to each stage. The client sees the projected entry and
model. The provider sees the header and model. The witness sees only
the program among application modules. These restrictions apply in
addition to shared support, framework objects and toolchain dependencies.
The [additional consumer](../../../tests/framework/finite-hidden/README.md)
sees the entry and contract before either provider or encoding is compiled.
It gets the same projected body. Its proof carries the unknown representation
through every call. The generic installation can import EntryLink with
neither concrete link on its search path. Immediately before each command
the worker checks all object directories against staged support and
successful compilations so far. This assumes one writer per case.

The plan now has 48 compilations and 57 commands with ordinary replay.
The separate per-root replay option adds a command. The entry audit
imports the emitter and the main audit. The [proof inspections](../finite-cost/rows.md)
follow both client proofs and check all 36 provider proofs on each branch.
`LinkedRows` joins them after the two installations. The checker validates
the paths, module graph, transitive closure, projection bytes, all three
sets of assumption reports and all four inspection logs. The
`stack` field in the trial receipt identifies the entry, row numbers,
source positions, replies, answer and scope.

The [`finite-public` check](../../../tests/framework/stack-entry/README.md)
uses the same call and installation checks on the `PublicEntry` client.
Pass the open stack directory, the public entry directory and an unused
external result path. This job uses prepared proofs. Its independent
reader also checks the outcome, the generated body and both prices.

## Existing tools and prepared inputs

An `argv` entry uses `call PHASE NAME` followed by the positional
`inputs` from the plan. The command runs once without a shell wrapper
and forwards its exit status. It retains the tool's original evidence
rules. Record stdout and stderr separately. A check can use a compiler,
start replay or write extra records where its own instructions say so.

Use absolute paths with no symlinks. `@new` names a nonexistent external
directory with an existing parent. `@catalog` and `@observation` name
existing files. Other path arguments name existing directories.
`@paths` is **one** argument, an ordered colon-separated list
of absolute module roots. Ambient Lean search paths and project overrides
are removed. The worker uses one Lean thread.

| Phase | Standalone jobs and prerequisites |
| --- | --- |
| 0 | `matrix`, `panel` and `overlap-controls` are protocol tests. `pilot` takes the [completed public pilot and original generated fixture directory](../pilot/README.md) for the `--generated` route. |
| 1 | `events` and `write` use the built [inspection](../inspect.md) and [spatial](../spatial.md) modules. `direct` and `shared` replay the separately compiled [shared checks](../pair/shared.md). Supply shared output, loop objects, reuse objects, transport objects, pair oleans and edit oleans in that order. |
| 1 | `record-policy` checks [policy-only changes](../pair/shared.md#policy-only-changes). Prepend the five policy modules and audit helper root to the shared path. |
| 1 | `record-prices` and `record-controls` check [eight paired uses](../pair/shared-cost/README.md) with no path arguments. |
| 2 | `view-cost` and `view-cost-controls` use the [pinned method and caller spans](../view-cost/README.md) and take no paths. |
| 3 | `partial-source` needs the native importer and tracked [partial input](../../../tests/framework/partial/README.md). |
| 6 | `proof-tokens` checks the source scan and reviewed non-code hits with no arguments. |
| 6 | `join` needs the [join modules](../join.md) and their guarded-move Program, with the audit helpers. `residual` takes the full object path including the prepared [residual overlay](../../../tests/framework/residual/README.md), CommandCost, EraseInput and Lake roots, in the documented order. `shadow` needs the [occurrence run](../occurrences/README.md) and its original public pilot. `shadow-controls` needs that occurrence run. |
| 6 | Append `-pair` to a stress job name to [add its missing strategy](../stress/paired.md), or `-review` to read both arms. After the catalog, sample and support directories or files, append the existing observation's `report.json` and the new or completed pair directory, respectively. |
| 8 | `pair` checks the [native pair](../pair/README.md). `transport` needs that directory and the [installed transport modules](../pair/transport.md), then writes the proof directory. |
| 8 | `routes` takes a verified Both build and a new output path for the [four binding choices](../pair/routes.md) in both include orders. |
| 8 | `substitution-cost` and `substitution-controls` check the [three provider inventories](../pair/substitution-cost/README.md) and both client orders. |
| 8 | `shifted-getter` replays the three prepared [getter modules](../pair/assembly.md#reading-the-shifted-field). Provide the complete ordered object path including assembly, link and audit support. |
| 9 | `lowering` runs [the focused check](../../../tests/framework/lowering/README.md) into a new output with the pinned Clang version, native importer, Algorithm, Binding and SelectionMode available. |
| 9 | `tick-binding` takes one ordered search path containing both prepared [increment binding modules](../../../tests/framework/lowering/tick-binding.md) and their dependencies. |
| 9 | `exit-stores` takes the complete module path for the two prepared [reached exit modules](../../../tests/framework/lowering/exits.md) and their imports. |
| 11 | `current-binding` replays [four prepared modules](../pair/current.md). Supply their full ordered object path. The checker does not rerun the DAG or receipt elaborators. |
| 11 | [Binding costs](../warm/bound.md). `bound` takes ranked inputs, meter directory and a new output. Save stdout separately. `bound-check` takes the same inputs, the completed output directory and the saved stdout file. `bound-controls` takes just the three directories. |
| 11 | `warm` takes the [ordered getter and support path](../warm/README.md) and a new directory. `warm-review` and `warm-records` read that directory. `warm-controls` and `warm-costs` take no arguments. |
| 11 | `ranked` takes the [original object directory, audit support, client and new output](../warm/ranked.md). `ranked-check` and `ranked-controls` take the resulting directory. |
| 11 | [Edited command measurement](../warm/whole.md). `command-cost` and `command-cost-check` take the ranked directory and a new or completed observation. `command-terms` takes those two completed directories and a new comparison directory. `command-terms-check` and `command-cost-controls` use all three completed directories. |
| 11 | `edits` uses the pair. `reuse` takes the pair, transport proofs and [edits](../pair/edits.md) with [Revalidate installed](../pair/reuse.md). `maintenance` tests a [completed maintenance directory](../maintenance/README.md). `editor` uses that directory and its [recorded snapshots](../editor/README.md). `choice` and `choice-controls` take [four probe directories under one parent](../choice/review.md) and the full recorded consumer search path. |
| 11 | `one-*` requires the [installed invocation modules](../../../tests/framework/invoke/README.md). For erase supply the EraseInput root, for combined the public, native, link and provider roots described there. `invoke` and `invoke-controls` take the [prepared audit record](../invoke-audit/README.md) from all five jobs. `prune-controls` tests [deletion and accounting](../../../tests/framework/pruning/README.md). `spec` uses the [original specification run](../../../tests/framework/specification/README.md) and writes a new inspection within it. |
| 11 | [`spec-check` and `spec-controls`](../spec-audit/README.md) take the specification run and one of its inspection directories. These commands only read records. |
| 11 | `diagnostic-test` requires the installed InvokeDiagnose, OwnerRegistration, Unique.ProgramB and their project imports. Supply one new external output path. |
| 11 | `diagnostic-panel` runs the [public probes and repairs](../applications/paired.md) with prepared invocation objects and an explicit support path. `diagnostic-review` reads an existing panel. |
| 12 | `open-cost` and `open-cost-controls` take the native translation directory followed by the [projected OpenEntry.lean file](../finite-cost/open.md). |
| 12 | `finite-cost` and `finite-cost-controls` read the [directory containing both native stack translations](../finite-cost/README.md). |
| 13 | `bad-supply` takes the [local tool directory, edited installation and new output](../edit-package/reject.md). `bad-supply-check` and `bad-supply-controls` take that installation and the rejection directory. |
| 13 | `package-*` and `controls-*` take the matching [installed project and verification output](../package-audit/README.md). `relink` takes the original Both project and output, the edited installation, relink output, approved portable edited source and separate edited reconstruction. Use only the [same local workflow](../edit-package/workflow.md). |
| 13 | `projected` takes the local tool directory, the edited bundle tree and a new output for [the projected client](../edit-package/projection.md). [`projected-check` and `projected-controls`](../package-audit/projected.md) take the original Both installation and output, the edited tree and the completed projection. |
| 13 | [Ordered package trial](workflow.md). `workflow-plan` prints the commands for a new external directory. `workflow-run` requires a new directory and `workflow-check` reads the completed trial. |
| 13 | `projected-original` takes the local tool directory, original Both installation and build, and a new output path. `projected-pair` and `projected-pair-controls` append that initial output to the four `projected-check` arguments. [Comparison and order](../edit-package/comparison.md) explains the timing check. |
| 13 | `occurrences-*` and `occurrences-controls-*` take the verification output directory and the matching [declaration observation](../package-audit/occurrences.md) JSON file for A, B or Both. |

For example, given an already verified public Both installation and its
original output, check the evidence and then exercise reader mutations.

```bash
python3 -IB "$dev/phases.py" call 13 package-Both "$project" "$build"
python3 -IB "$dev/phases.py" call 13 controls-Both "$project" "$build"
python3 -IB "$dev/phases.py" call 13 occurrences-Both "$build" "$observation"
python3 -IB "$dev/phases.py" call 13 occurrences-controls-Both "$build" "$observation"
```

The last two commands read the raw output of `Occurrences.lean` for
that exact build. They check module identities, roles, declaration slots
and duplicate handling. The mutation tests change the data in memory.
Neither command reruns the observer or awards ordinary replay credit.

For the eleven diagnostic cases and moved-site supplement, set `invoke`
to the root containing the six prepared objects under
`tests/framework/invoke`. Supply `support` as one ordered search path
including EraseInput, TreeLibrary, CombinedBindings and their public and
native dependencies. The first command builds and replays the panel,
then checks the reports. The second reads the existing logs and tests
mutations without invoking Lean.

```bash
python3 -IB "$dev/phases.py" call 11 diagnostic-panel "$invoke" "$support" "$new"
python3 -IB "$dev/phases.py" call 11 diagnostic-review "$new"
```

Use `python3 -IB "$dev/phases.py" call 11 diagnostic-test "$new"` for
the [scripted UniqueInt pair](../../../tests/framework/invoke/README.md#scripted-diagnostic-and-controls).
It runs the two documented commands in order, passes the newly written
`probe.log` to CheckDiagnostics and keeps each command, exit status,
stdout and stderr. Both must succeed with empty stderr. The first must
report one missing bound, one unavailable rule and a repaired operation
at line 12 column 15, followed by the root obligation for explicit replay.
The second must confirm rejection of all four mutations. Input checks
cover the pinned scripts, the native source labels and presence and byte
stability of installed project imports. Their installation remains trusted.
The single UniqueInt test is separate from the panel. The panel withholds
the mutation label from the classifier. Neither is a human usability study.

The protocol tests inspect all source graphs and command templates.
They simulate driver and child dispatch, including failures. These checks
give no evidence of a live proof job or of a full phase passing.
