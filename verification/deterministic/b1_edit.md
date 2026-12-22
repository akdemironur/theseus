# Checking the Count and Reset edits

Count changes a hit and retains the proof for a miss. Reset changes
cleanup and retains the null branch. Each module contains a second,
independent getter. The [binding checks](warm/bound.md) run inside each
edited parent. The [ranking argument](warm/ranked.md) and the
[final assignment checks](pair/sibling.md) constrain which local proof
can be reused.

This implementation covers the `edit` and `reuse` rows. Its outputs are
a series of paired differences, costs and evidence for semantic review.
All readers leave acceptance open. The [editor](editor/README.md)
observations have their own protocol.

## Reviewed order

Use Python with `-IB` at the checkout root. Import the flat warm modules
once, serially, before any workers start. [The loader](b1_edit_lake.py)
checks module paths and restores the previous aliases. In particular
the SDK reader and the warm reader have different modules named `check`.

The [coverage review](b1_coverage.py) assigns one serial wave per slot.
For each row and case there are five trials. Each arm has separate
`fresh` and `repeat` outputs. Odd trials follow table order within a row.
Even trials reverse the arms. There are 60 edit slots and 40 reuse slots.

| Row | Arm | Module source | Starting inventory |
|---|---|---|---|
| edit | clean | direct | Separate support without a prior measured module or proposal |
| edit | warm-lake | direct | Copy of the original Lake package |
| edit | warm-reuse | subproof | Equivalent isolated copy plus proposals at edit time |
| reuse | declaration-only | declaration | Copy of this row's own original package plus getter |
| reuse | subproof | subproof | Equivalent isolated copy plus getter and local proof |

[Baseline binding](b1_edit_baseline.py) derives the full command and
environment from the run root, pinned sources and single released slot.
The first arm owns one original package per row, case, trial and pass,
including when that arm uses subproof reuse. The CLI creates the
`edit-<slot digest>` directory itself. Keep outer status and both raw
streams elsewhere. Hash stdout including the terminating newline.

[Review preparation](b1_edit_review.py) checks the plan and reconstructs
all 100 command digests. Its `prepare` arguments are release, snapshot,
plan and review paths, review digest, run root, joins root and options
digest. Use disjoint absolute sibling directories outside the checkout.
The return values are the source roster, slot map, reviewed roles and a
separate comparison policy. Independently authorize the canonical SHA-256
of this policy after approving the plan. It depends on the review digest.
Putting its own digest inside that review would create a cycle.

## Work inside one slot

The first preparation regenerates A, B, both include orders and both
edits with native readbacks, compiles the common library, records the
import closure and replays support. It builds both original parents,
replays them and exports two proof nodes, their tapes and the independent
getters. Checked-in fingerprints constrain these exports. The files for
this trial must originate in this trial. An edited package receives only
the payloads allowed for its arm.

[The arm controller](b1_edit_arm.py) copies the inventory and checks it
before installing the edit. It builds just `MeasuredCount` or
`MeasuredReset` and requires named replay. The clean arm has its own
preparation and builds `EditInputs` locally. The Lake reader checks the
three-job dependency transcript, six-job measured transcript, exact
trace commands, setup, diagnostic positions, source and artifact
inventories. A replayed dependency must name its actual origin. A
replayed measured module fails. Fingerprints in Lake metadata cannot
replace the separate SHA-256 checks.

The common support includes both translated revisions.
[ReuseCount](../../tests/framework/edits/ReuseCount.lean) and
[ReuseReset](../../tests/framework/edits/ReuseReset.lean) already contain
proofs for both operations. The experiment concerns rebuilding the
measured modules over this support. The dependency audits must exclude
shortcuts through earlier proofs. This is a public comparison.

## Post-measurement checks

Count finishes before Reset within each row. The other parent in a warm
copy is still original. [The join](b1_edit_join.py) combines the edited
Count and Reset objects from **different** slots of the same arm, trial,
row and pass. It checks matching support hashes and `EditInputs` bytes
and stages only those two parents. It rejects path-dependent object drift.
No measurement loads a later arm.

1. Reconstruct every slot through `checked_observation` with the reviewed
   role and outer stdout digest. Give the first arm no baseline pin.
   Propagate its verified baseline digest to the other arms in its group.
   Run `b1_edit_baseline.reduce_series` before comparing any groups.
2. Between the last measured wave and its immediate successor, process the
   twenty groups in first-occurrence order, serially. Pass the live
   observations, authenticated group policy and exact bound environment
   to `b1_edit_join.process` with `writing=True`. Retain a separate digest
   of each comparison's `report.json`. This work precedes checkpoint 11.
3. Each comparison checks the live witnesses, getter and parent proof
   edges, selected ranking evidence, local judgments, assumptions and
   named replays. Test changed priority, negative lookup, destructor,
   lifetime and final sibling assignment. `ReceiptCoverage` exercises
   missing, unknown, trailing and swapped ordinals. It requires
   `Plan.Loaded.reject` and excludes both assembled receipt parents.
4. Pass the arguments of `prepare`, then the authorization digest,
   event file and its independent SHA-256 to `b1_edit_review.check`.
   The reader reopens all slot and comparison receipts. It rejects
   repeated receipts, unmatched roles, missing preparations, escaped
   intervals, overlap and a late comparison.

The authenticated JSON event projection uses schema
`theseus.b1-edit-events/1`, `authorization`, `measured`, `joins` and
`nextWave`. Both ordered lists contain `name`, `command`, `receipt`,
`startNs` and `endNs`. For measurements these identify the slot key,
canonical job digest and raw stdout digest. For joins use the directory
basename, group policy digest and report digest. All clocks are monotonic
nanoseconds on one host. `nextWave` contains `wave` and `startNs`.
The supervisor must authenticate real process boundaries, outcomes,
the next wave and the projection itself.

## Costs and decision boundary

[The reducer](b1_edit.py) keeps each parent and getter interval and all
other commands. Count has 13 unnamed setup or reporting commands and
Reset has 14. Each also has a site declaration with two auxiliary proofs
and three checking intervals. Raw heartbeats equal search plus checking
plus elaboration. Setup, validation, replay reads and the three marked
dependency reads are subtotals within elaboration. Keep staging, import
discovery, gaps and child resource records separate. Never add nested
clocks to their enclosing wall time.

For each case, pass and control, subtract the reuse arm from that
control in each trial, then take the middle of five differences.
`editMediansPositive` requires positive medians for policy visits and
whole-module elaboration against both direct controls. The separate
declaration comparison reports omitted visits and the price of validation.
No elapsed-time threshold applies. The absence of explicit resolution
visits alone cannot exclude equivalent work elsewhere.

| Planned work | Units | Children per unit | Child receipts |
|---|---:|---:|---:|
| Original packages | 40 | 50 | 2,000 |
| Separate preparations | 20 | 43 | 860 |
| Edited arms | 80 + 20 | 2 or 3 | 220 |
| Edit comparisons | 10 | 34 | 340 |
| Reuse comparisons | 10 | 27 | 270 |
| Total | | | 3,690 |

These are static counts. They exclude nested processes, the enclosing
supervisor, failures and retries. There are 180 physical support copies.
The supervisor must charge preparation of the pinned project build,
authenticate every installed dependency and executable before use, keep
those inputs immutable and preserve each attempt. This build is needed
before checkpoint 11. The later [delivery build](b1_installations.md)
has a distinct checkout. Failed jobs block reduction. Their evidence and
any new attempt require separate accounting.

## Verifying the installed dependencies

[The origin reader](b1_edit_support.py) authenticates the installed
inputs used before checkpoint 11. The original seed and successful
incremental build need independent supervision. A digest computed
after the fact cannot establish the history of a cached object.

Give the trusted supervisor the reviewed source roster and a
`b1_edit_support.Request` with the review digest, seed and build
receipt digests, monotonic build completion time, checkout and
toolchain roots, and the paths of Python and Clang. Match the pinned
`$HOME/.elan` location used in the Lake traces. Keep the checkout and
libraries immutable from handoff through reinspection. Use the
separate run and comparison directories for outputs.

1. The producer of the inventory serializes
   `b1_edit_support.describe(src, request, b1_edit_baseline.sources())`
   with `b1_edit_support.encode`. Pin the exact bytes with their final
   newline outside the checkout and toolchain. Establish the seed and
   build identities before trusting the inventory.
2. Call `b1_edit_review.preflight(src, review_pin, request, receipt, origin_pin)`
   before launching the first slot. Pin this returned record separately.
   The check rebuilds the inventory from supervisor-supplied paths. It
   checks source sizes, executable modes, object headers, project coverage,
   tool paths, search order and the absence of earlier proof modules.
3. Use `b1_edit_review.supported` with the same arguments as `check` plus
   keyword arguments `request`, `receipt`, `origin_pin`, `before` (the
   preflight file) and `before_pin`. This path requires a completed
   preflight by the first outer start. It recomputes the inventory
   and follows the actual import log at all 60 preparations. It covers
   project, package, local and system files including `.olean.private`,
   `.olean.server`, `.ir` and `.ir.sig`. System inputs stay in place.
   The result binds a digest of those inputs for each closure.
4. Charge inventory generation, preflight, copying, import discovery,
   hashing and independent verification to the outer record. The
   original module heartbeat comparison stays unchanged.

Two matching inventories cannot establish immutability between reads.
The supervisor owns that property, package origin, system libraries
outside the listed roots, process isolation, clocks and attempts.
The slot CLI alone cannot supply these guarantees.

The 19 origin tests and seven consumption tests use synthetic inputs.
They cover a resealed substitution, changed tool locations, a changed
system signature, late preflight and duplicate preparation. A metadata
inspection of the installed Lean 4.37.1 library found 15,951 files,
2,657 object headers and no orphan companions. This inspection does
not certify any particular build.

## Development checks

From the repository root the following commands exercise the public
source binders and synthetic records without launching proof jobs.

```sh
v=verification/deterministic
for suite in edit edit_trace edit_arm edit_baseline edit_join edit_review edit_support edit_consumption
do
  python3 -IB -W error "$v/test_b1_$suite.py" -v || exit 1
done
```

The original six suites passed 94 tests. Two more arm tests cover the toolchain location and output paths that contain a module name. The counter reader also consumed twelve
previous development views over both cases and all three source modes.
The dependency and two original module log layouts matched existing
Lake output. The six generated modules `JoinInputs`, `JoinLive`,
`ReceiptCoverage`, `SiblingCount`, `SiblingReset` and `SiblingAudit`
compiled against prepared public objects. Named replay acknowledged
all six in 7.54 seconds. Five elaborations emitted an installed-version
warning from the tool dispatcher. These checks establish source and
reader compatibility only. A production receipt requires the pinned
environment and strict diagnostics. The paired measurements, cross-arm
object equality and total costs remain unestablished.
