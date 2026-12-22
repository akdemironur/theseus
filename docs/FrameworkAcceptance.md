# Clean framework reproduction

[The acceptance driver](../scripts/framework_accept.py) is opt-in. It
runs heavy checks one at a time. A full run can take many hours and
needs substantial disk space for four builds, generated modules, native
observations, fresh replay and logs. Use an otherwise idle Linux host
with the [launch toolchain and profile](FrameworkProtocol.md). Check the
[trust boundary](LogicAudit.md) before running either a checkout or its
compiled proof objects.

The [stage list](../scripts/framework_accept_plan.py) includes the
three original transfer trials and the first two assisted plans. It
rebuilds the launch version and all three engines. Each attempt keeps
its original classification. An unrestricted run requires every stage.
Use the resulting ledger to distinguish the requirements below from
observed results on a particular machine.

## Start and resume

Run at the root of a Git checkout with the launch, v1 and v2 commits in its ancestry
and the reproduction scripts committed. The driver selects HEAD. Use a
new output directory outside that checkout. Choose a persistent volume
with space for multiple builds and hundreds of generated proof directories.
A small memory-backed temporary directory can fill up. The example uses a
sibling of the checkout. Keep it at the same absolute path when resuming.
No campaign is scheduled.
The driver records the literal tool search path. Keep it the same on
every invocation. The example uses the pinned tools under Elan, Cargo
and the system directories, without temporary session directories.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
python3 -B scripts/framework_accept.py plan
python3 -B tests/framework_accept.py
work=$(mktemp -d "$(dirname "$PWD")/theseus-run.XXXXXXXX")
run="$work/reproduction"
python3 -B scripts/framework_accept.py run "$run"
python3 -B scripts/framework_accept.py check "$run"
cat "$run"/*-tables/comparison.md
cat "$run"/*-tables/supplement.md
cat "$run"/*-tables/transfer.md
```

For just the checkout and dependency checks on another new directory,
append `--through pins` to both commands. To continue from that prefix,
use `python3 -B scripts/framework_accept.py resume "$run"` and then
`python3 -B scripts/framework_accept.py check "$run"`. Keep the reserved
draws unused through development. Exit 0 with `--through` means only
the named prefix was required. A failed command, missing successful
stage, changed input or invalid report causes an error. Resolve it before
proceeding. Keep the entire output directory, including failed attempts.

* The default source cache is `.lake/packages` in the starting checkout.
  Alternatively pass `--packages /path/to/packages` to `run`. It must
  contain Git checkouts of `iris`, `batteries` and `Qq` with the manifest
  revisions available. The driver makes independent local clones at the
  exact pins and verifies their origin URLs, clean state and absence of
  compiled objects. It builds with Lake's download cache disabled. Install
  the pinned Lean toolchain, GCC, Clang, Rust, Clippy and rustfmt in
  advance. Cargo runs offline using its local registry and the locked
  source crates. Populate that registry before starting, for example with
  `cargo fetch --locked --manifest-path fuzz/Cargo.toml`.
* The current arm is a detached clean clone. The legacy arm uses a Git
  archive of `8772193d19f1f150ca49e62bc7a63001c370762a`, checked against
  the frozen tree. A separate archive of `d7a1194` supplies the v1 engine
  and the original measurement scripts. The v2 archive uses the
  [plan's revision and tree pins](../scripts/framework_accept_plan.py).
  The original working tree contributes no untracked files, previous
  project builds or generated answers. All four trees verify
  the Lean and Cargo pins and both upstream ring files. The initial
  builds are cold project and dependency builds. Subsequent measurements
  use those dependencies, new output directories and pinned CLI copies.
  OS and installed toolchain caches are outside this comparison.
* Keep the local acceptance scripts and their in-process readers at the
  selected revision. Unset `THESEUS_PROJECT`. Before starting and at each
  source check, the driver compares those files with the clean clone.
  It includes the first-round selection, invocation and published results,
  all assisted provider files, every oracle matched by the reports and
  the imported emitter modules. It also checks top-level Lean files
  because the evaluator reserves their module names. An added module,
  missing file or indirect path in these inventories stops the run.
  Transfer readers load the listed source files with temporary import
  names so another round's `inputs`, `streams` or `paired.oracle` cannot
  supply them. Neither proof archives nor run directories supply readers.
* The driver records version strings, host resources, the environment,
  input hashes, arguments, exit status, elapsed time, peak child RSS and
  evidence digests in `ledger.json` and the numbered stage directories.
  Each command has a separate log and regression directory. Neither
  campaigns nor kernel replays overlap. Lean defaults to one thread.
  The central fresh replay uses two.
* `check` validates the ledger, current trees, saved commands, raw evidence
  digests and derived counts. It reconstructs the tables for comparison
  with the saved text. It performs no new proof, generator or timing run.
  The [supplement](FrameworkMeasurement.md#embedded-guidance-and-measured-stages)
  reports annotation ranges and the distributions from both measured arms.
  `resume` performs those same checks on the successful prefix, then
  creates a new attempt directory for each remaining stage. Previous
  successes retain their original timings. Never count them again.
* A stopped stage can be retried only if all four trees, including build
  outputs, still match the checkpoint. Ensure no interrupted jobs remain
  active. If a partial build, a source edit or a toolchain change invalidates
  the checkpoint, preserve the evidence and restart in a new directory.
  These local digests detect drift. They do not authenticate a deliberately
  rewritten ledger.

## What the stages check

| Group | Evidence |
|---|---|
| All four builds | Pinned dependency sources, independent Iris and project builds, version manifests and CLI digests |
| Translation and tutorial | Fresh and read-only native imports for every checked-in generated module, byte comparisons, native probes, clean tutorial and the verifier's Lake dependency lookup, both award examples and the [external tutorial](Tutorial.md) with a restricted tool search path |
| Ordinary checks | Full deterministic suite, current axiom inventory, contracts, links, controls, source and registration audit |
| Rust and generators | Formatting, Clippy with warnings denied, all 16 generator, shrinker, diversity and replay checks, frozen draw manifest |
| Evaluator controls | Match the complete [v1 snapshot](FrameworkFreeze.md) and check six development reports, including blocked groups, hidden dependencies and unchanged rechecks. Validate two separate stateful open callers and eight module replay invocations |
| Transfer | [First selection](#first-transfer-and-its-controls), [second selection](#second-transfer-on-the-archived-engine), [third selection and history proofs](#third-transfer-and-history-proofs). Reconstruct nine ledgers including the failed attempts, original controls and assistance |
| Central replay | New `tests.Audit` object and complete resolved import inventory, including every framework and application module, followed by `leanchecker --fresh` |
| Synthetic replay | Two intentionally conflicting synthetic cases, a fresh root, and rejection of altered or incomplete evidence |
| Differential | Serial `scripts/check.sh --fuzz` with seed 20261218, four exact Rust invocation counts and `fuzz/coverage.py --check` against the full log |
| Fixed comparison | 21 tasks, 27 targets per arm with fresh and repeat elaboration. The meter checks theorem roles, statuses, fresh imports, links and audits. Run and regenerated reports must match |
| Cost and stress | [Two cost scopes](FrameworkCosts.md), calibration, separate infrastructure and supplementary caller costs, and all 40 paired [stress measurements](Stress.md) |
| Original proof campaigns | Seeds 20261218 and 8731209 with six draws per family, 20261219 with three draws and 69 edges. Check all 309 inputs by key and digest, 339 witnesses, 213 controls and 1,236 native observations |
| Framework campaigns | Recheck all 309 frozen rows in six groups, then seed 71849361 with six draws per family. Retain automatic and assisted classes, failed attempts, overlaps, execution modes and the original per-family timings |
| Generated source costs | [Emitter inventory](FrameworkEmitters.md) from the same nine replay reports. Count templates, drivers, expanded uses and generated Lean files separately in `aggregate/emitters.json` |
| Generated replay | All 618 paired cases and a separate group of 96 fresh cases. Check every submitted module against imports, then a fresh root per group with the common dependency union and one representative. See [GeneratedReplay](GeneratedReplay.md) for the precise distinction |
| Additional capabilities | Ten separately resumable groups with independent selector, module, control and observation checks |
| Tables | Matched timings by task, mechanical and authored tokens by family, medians and generated outcomes, plus final Git diff and status checks |

The stage checks consume the committed manifests and reports. A changed
inventory requires a new reviewed revision and a new run. Keep prior draws
and timings separate. If the coverage check fails, inspect the serial log
before updating any published measurement. The driver never changes
published tables in the source tree.

The `evaluation-controls` stage runs the three [development fixtures](FrameworkEvaluation.md)
in fresh directories. The smoke test checks its initial result, two failed
submissions, an assisted completion and an unchanged recheck. The interface
fixture checks two initial cases together, with three body groups, two
direct callers and a charged mathematical law. The controller compares
the per-module statuses, first-attempt credit and evidence hashes, even
on failed submissions. The two other open callers exercise public storage
and method contracts. Their native translations, contract modules and
callers are replayed independently. These are development checks only.

The standalone [ordinary script](../scripts/check.sh) checks the open
interfaces before the default full build. An export of `f722ae7` with no
project build products failed at the first import in `tests/LogicClients.lean`.
The one-line reproducer was `import Theseus.Framework.Automatic.Series`.
Building that module before the early checks also provides `ScalarMode`.
The [standalone import test](../tests/framework_accept.py) checks the
transitive imports of the early targets so a preceding full build cannot
hide this ordering error.

The original generated proof campaigns rerun the legacy scripts against the
current checkout. They preserve each selected C++ input and prediction, and
apply the [strengthened dependency audit](../fuzz/ProofAudit.lean). The
fixed legacy timing arm uses the launch archive and its own CLI. Each generated
group's CLI copy must match the current build, and its recorded revision
must match the detached checkout. All 309 legacy rows must also identify the
current [API manifest](LogicVersion.sha256) by digest.

For [generated replay](GeneratedReplay.md) the 618 paired cases require
856 legacy and 2,144 framework module checks. The separate 96 cases
require 678 checks. Shared support modules count once per case using
them. The aggregate must name the same case reports in order, with the
same inputs, digests and counts.

## Additional capability checks

Each of these ten stages checks its own required counts.
The acceptance run records the achieved counts in each successful attempt
of `ledger.json`. Earlier development runs, synthetic controller tests and
the sixteen-family comparison are separate evidence. No extension can
increase the number of successful frozen comparison or transfer cases.

The first range reader looked for `000-reverse` in a caller batch. The
[caller driver](../fuzz/range_clients.py) numbers the expanded tasks, so
that result is in `001-reverse`. The [body driver](../fuzz/range_proofs.py)
numbers draws before expanding them. The [layout test](../tests/framework_accept.py)
checks both conventions. Development replays at 491221:0 and 391021:0 with
fresh draws at 84026015:0 and 84026012:0 respectively passed all eight
rows, 37 axiom checks and 32 native observations. All eight required the
coalesced search retry.

| Stage after `extension-` | Covered behavior | Rows | Native observations | Axiom checks | Expected Lean rejections |
|---|---|---:|---:|---:|---:|
| sources | [Source selection](../fuzz/SourceViews.md), moved reference-array methods and integral conversions | 12 | 40 | 40 | 8 |
| orders | Both parameter orders and rejection of a singleton answer | 2 | 8 | 12 | 2 |
| ownership | [Effects](../fuzz/EffectClients.md), [borrowing](../fuzz/Borrowed.md) and lifetime renewal plus [array disposal](../fuzz/Disposal.md) | 8 | 32 | 48 | 22 |
| conditions | Loop, effect and cleanup obligations, [two framed writes](../tests/framework/ConditionsStore.lean), nested branches, [two range proofs](../fuzz/RangeProofs.md) and [effectful while loops](../fuzz/WhileVCs.md) | 12 | 48 | 61 | 24 |
| exceptions | Three constructor unwind positions, ordinary and constructor calls with catch or termination | 14 | 56 | 58 | 0 |
| collections | Overlapping ranges, [queue calls](../fuzz/BorrowedClients.md), direct and counted [ring traversal](../fuzz/Circular.md) | 10 | 40 | 66 | 0 |
| owners | Unique and list variants, combined payment, short-circuit calls and [mixed locals](../fuzz/MixedLocals.md) with ordinary returns, early returns and arbitrary call sequences | 24 | 96 | 140 | 16 |
| contracts | Guard, [search](../fuzz/SearchClients.md), guarded histories and assisted rollback | 14 | 56 | 84 | 26 |
| growth | [Growth body](../fuzz/GrowthBody.md) and altered increment | 4 | 8 | 4 | 2 |
| workers | [Scoped workers](../fuzz/ScopedClients.md), schedules and native release histories | 2 | 8 | 16 | 2 |
| Total | 31 selectors | 102 | 392 | 529 | 102 |

`plan` publishes the drivers, arguments, points, seed assignments and
module names under `extensions`. Each selector uses a recorded development
point and one new draw at index zero, with seeds 71952101 through 71952131
reserved for final acceptance. Keep these draws unused during development.
Variants have separate rows. For example, one draw exercises a reference
and a member conversion. Each stage can resume independently after the
previous successful prefix. Every command starts with its own empty
regression directory. Several drivers also isolate regressions under
their own temporary root.

The ownership counts include two extra array refutations and two
rejected array claims per draw. Each renewal also checks three ways
of violating ticket conservation. The earlier rehearsal totals below
describe the original controls before those additions.

The controller compares the submitted cases with a second invocation
of the locked generator. It checks the embedded source digest, module
inventory, axiom reports, controls and stored observations. Each positive
case has a separate `leanchecker -v` replay using the case directory
first on the import path. Each while pair shares one ten-module replay
and one check of both axiomatic closures. Mixed locals and moved reference-array checks
perform that replay inside their own runs. The reference-array wrapper
calls the existing site verifier and saves the command records and the
valid modules before the two controls overwrite the import. The separate
moved search-header check runs in the ordinary suite. A changed growth
header rebuilds its dependent declarations. These replays use installed
imports. The common framework closure is checked in the central fresh
replay.

Each of the two moved-header cases checks three methods at four selections
without executing a client natively. The two incorrect growth increments
stop at the intended body obligation. These four rows account for the
difference between 102 rows and 98 sets of four native observations.
The rejection column counts failed Lean elaborations required by the
drivers, excluding stale import checks and proved mathematical refutations.
Axiom counts include links, witnesses and refutations. The numbers do not
measure independent client closures. Scheduled paths, complete sets and
coalesced searches remain distinct in the per-selector records.

The order campaign preserves the narrow [D1 report](../DISAGREEMENTS.md).
A mismatch is admissible for reporting only at replay `427007:1`, with
the documented source digest, pinned compiler versions, allowed set
`{153,172}` and observations `188,188,153,153`. It remains a native
comparison failure and is labeled `D1 mismatch`. The controller requires
the full two-outcome model and proof. An unclassified mismatch or any
mismatch on the new draw stops the run. Preserve that attempt for review.

### Development rehearsals

The [opt-in rehearsal](../scripts/framework_development.py) uses separate
seeds 84026001 through 84026031. It preserves the stage command logs and
attempted rows even when a comparison fails. Use a built checkout, with
the prerequisites for each driver. Keep the output at its original path.
For a single selector the following sequence also checks the saved run
without recompiling any proof.

```sh
cargo build --locked --manifest-path fuzz/Cargo.toml --examples
work=$(mktemp -d)
python3 -B scripts/framework_development.py run "$work/moved" --only sources.1
python3 -B scripts/framework_development.py read "$work/moved" --only sources.1
```

Omit `--only sources.1` for all selectors. Both commands return failure
when any selector fails. The independent comparison yielded the following results.

| Result | Selectors | Rows | Native observations | Axiom reports | Lean rejections |
|---|---:|---:|---:|---:|---:|
| Passed all checks | 30 | 100 | 384 | 509 | 90 |
| Failed native comparison | 1 | 2 | 8 | 12 | 2 |
| Attempted | 31 | 102 | 392 | 521 | 92 |

The 100 accepted rows included 661 module checks. The remaining selector
paired the known replay with `84026004:0`. Both proofs passed and both
native comparisons failed. The new draw stopped that selector before its
automatic kernel replay. All eight modules were subsequently replayed
separately. The [D1 record](../DISAGREEMENTS.md#d1-during-development-of-the-clean-run-checks-2026-12-20)
preserves both reductions, the neighbor and the additional draw.
The strict result stays in the denominator. These are development checks,
outside the frozen comparison, transfer and final acceptance inventories.

## First transfer and its controls

The [historical checks](../scripts/framework_accept_history.py) reproduce
the [original round](../transfer/round1/InitialResults.md) before any
repairs. The v1 build supplies its own importer and receives the four
historical jobs. The first two rebuild and check the evaluator fixtures.
The transfer stage reimports 39 programs, checks 369 proof groups with
their original failures and requires 429 successful observation stages.
The control stage replays all 24 generated points, checks the generator
and shrinker, confirms the three reduced caller failures and repeats the
synthetic tie reduction. Verification reads the ledgers again, including
the exact negative diagnostics, without running commands from them.
These are requirements for the fresh serial trial. A successful historical
check still gives zero first-attempt linked cases.

## Rechecking the first selection

After the v1 controls, `v2-build` builds the archived [second engine](FrameworkFreezeV2.md)
and saves its CLI. The [two subsequent stages](../scripts/framework_accept_round1.py)
use that archive and CLI on the same first-round sources. These are
requirements for clean acceptance. Both receive zero automatic credit.

* `v2-recheck` requires the original proof bytes. It expects 36 open
  callers, three specific unused-premise diagnostics, 48 provider
  attempts with five named obligations each, 39 matched controls and
  the repaired reduced examples. It verifies the original input receipt,
  exact ledger totals, errors and blocked dependencies.
* `v2-assisted` prepares a new proof plan using the billed representation
  and method proofs. Require all 906 groups including 537 helper groups
  and 39 controls. The reader checks the input chain, plan, closure,
  provider cost and outcome records independently of the saved summary.
  It compares charges and individual cases with the
  [assisted development results](../transfer/round1/Assistance.md#development-result).
  Run-specific times and artifact sizes stay in separate ledgers.

The current engine repeats each first-round plan after the historical stages.
`v3-round1-recheck` uses the original v1 attempt and its first ledger.
All 369 outcomes must match the v2 recheck, including the 78 blocked groups
and the 39 controls. `v3-round1-assisted` uses the archived 906-group
plan unchanged. It requires 39 complete cases with all helper, link,
safety, witness and control checks. The evaluator binds this recheck
to the v2 assisted ledger, which retains its receipt for the original v1
attempt. Each new report carries zero automatic credit. The reader
checks the current engine, commands, proof bytes and individual outcomes
again without executing saved commands.

## Second transfer on the archived engine

The serial stage [`v2-transfer`](../scripts/framework_accept_round2.py)
uses the full source tree at `0b2d9377` with its own build products and
the [second selection](../transfer/round2/InitialResults.md). It checks
the streams, explicit replay and generation of all 39 inputs and proof
plans. It runs the proof and observation checks, then joins the two
ledgers. A fresh reader reconstructs the entire result and compares the
published records after excluding machine and timing fields. The stage
requires 908 groups, 429 observation stages, 36 open callers and 10
complete cases. A new success in this archive also invalidates the
comparison. Run subsequent repairs as distinct stages.

The `v2-nested` and `v3-nested` stages use the same
[early returns](../transfer/round2/Returns.md), including smaller
inputs and a different public interface. Each requires 45 groups.
The original stage must reproduce the unresolved call and premature
control failure. The current stage checks completion at the same
contract and the exact false equality left by the control.

The `v3-fresh-paired` stage checks [another six draws](../transfer/round2/PairedClients.md)
and an explicit replay, a typed reduction and a neighboring funded case.
Require 80 groups across the nine cases, six taken early returns, nine
matched controls, 36 native observations and seven corruption checks.
These draws use the repaired providers and receive zero first credit.

The third engine first checks its [freeze](FrameworkFreezeV3.md) in
`v3-snapshot`. After the controls, `v3-round2-recheck` and
`v3-round2-assisted` each validate and copy the original proof archive.
The first requires the original attempts, including all 29 helper
diagnostics. The second checks exactly the three corrected helpers
against the pinned proof and caller inventories. Both require a new
429-stage observation ledger, 39 open callers and zero additional
automatic credit. Require ten complete cases on recheck and 39 with
assistance. Compare the outcomes and bills with the
[published results](../transfer/round2/Assistance.md) before using
either ledger for a subsequent audit.

## Third transfer and history proofs

The [third selection](../transfer/round3/README.md) uses the frozen
current engine. The `v3-transfer` stage checks the four streams and
replays `83712517:5` in the paired stream. It reconstructs and checks
the initial proof and observation ledgers. The independent reader
requires the [published outcomes](../transfer/round3/InitialResults.md)
including 39 linked first-attempt clients, 870 positive and 39 negative
groups and 429 observation stages. Require all three single-library
families to pass. The providers are interactive.

The `v3-history-audit` stage uses those original proofs alongside
the two earlier assisted plans checked on the same build. It verifies
[arbitrary admitted prefixes and actual law uses](FrameworkHistoryAudit.md),
replays the checked modules and runs 13 corruption controls. The audit
requires 117 callers, 144 provider occurrences and exactly seven unused
law parameters across the selections. This stage cannot change a score.

The [transfer tables](../scripts/framework_transfer_table.py) reconstruct
each trial from its own group records and charged inputs. See
`transfer.json` in the tables directory for expanded and distinct lines,
tokens and file counts per role. Distinct charges count identical bytes
once within a role and trial. The Markdown table includes proof-stage
timings, blocked groups, matched controls and full versus open successes.
Inspect the observation ledgers separately for native and model timings.
A successful prefix from a different driver or plan cannot resume as a
new run.
