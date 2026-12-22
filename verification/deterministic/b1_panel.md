# Matched noise and impact observations

The [controller](b1_panel.py) uses the [direct plan](panel/README.md) and
the unmodified B0 meter for both revisions. Its scope is the known matched
comparison in phase 0. It has no ownership of edit, reuse or invalidation
jobs. The tests use synthetic evidence.

## Reservation boundary

One independent clean export and one invocation of the meter belong to one
trial-arm. Inside `framework_measure.measure`, each target gets fresh and
repeat subdirectories in that order, then the meter advances to the next
target. Running the meter separately for each pass would duplicate the work.
Each owner has two slot keys, 54 individually charged target evaluations
and one enclosing interval. Keep each pass key distinct in the reader and
charge shared setup once to the owner.

| Row | Odd trials | Even trials | Owners | Pass keys |
| --- | --- | --- | ---: | ---: |
| noise | B0a then B0b | B0b then B0a | 10 | 20 |
| impact | B0 then B1 | B1 then B0 | 10 | 20 |

Complete noise before impact. Use an exclusive serial wave for each owner.
The public panel covers 21 tasks and 27 target pairs, including both links
to the shared search theorem. The 16-task economic panel is a reporting
subset. The B1 measured plan, frozen inventory, legacy map and measuring
code are currently byte-identical to their B0 versions. Changes to these
inputs need a separately reviewed plan. The recorded B0 and B1 project
source rosters remain distinct.

## Supervised interface

Start at the reviewed project root with Python in isolated mode and bytecode
writes disabled. Obtain `src, slots, commands` from
`approved(release, snapshot, plan, review, pin, root)`. Use the resolver and
outer ledger checks separately. Never launch the anchor argument vector
by itself.

* Before work the supervisor authenticates a pristine B0 archive at
  `root/panel-inputs/b0` and the pristine canonical 8772193 archive at
  `root/panel-inputs/launch`. Keep these read-only. The reader checks the
  full B0 source roster and the canonical bytes consumed for retained
  declaration moves. The supervisor verifies provenance and prices this
  shared prerequisite separately.
* Call `produce(root, src, slots, commands, pin, index, preceding, prepare, invoke)`
  for one reviewed owner. The first index is zero with no predecessor.
  Subsequent calls require the previous supervisor-authenticated stamp.
  The export path must be new. No prebuilt product may be supplied.
* `prepare(origin, project)` creates that owner's archive export at
  `project` and supplies pristine dependency checkouts at the pinned
  revisions using the offline procedure of `scripts/framework_accept.py`.
  Use an exact tracked file export without a top-level Git directory.
  Authenticate archive revisions, dependency contents, cleanliness, tool
  identity, host and serial isolation independently. Return the lower-case
  SHA-256 of a unique supervisor preparation record with owner, paths,
  inputs, commands, clocks, costs and results. Seal and retain this record
  independently. Its digest is opaque to the panel reader.
* `invoke(step, stdout, stderr)` supervises a single frozen command and
  writes both byte streams separately. The descriptor contains `name`,
  `cwd`, `env` and `argv`. Return a mapping containing integer `exit`,
  `cpuUs` and `peakKiB` and two load-average triples `loadStart` and
  `loadEnd`. CPU covers descendants. Apply the reviewed outer resource
  policy. The pinned meter enforces its own 240-second per-stage deadline
  and original proof budgets. The five calls build Iris, build the
  project, check LogicVersion, run the meter and regenerate its report in
  a separate process. The controller copies the CLI before measurement.
* Seal every receipt, failure and outer event. A measured failure with
  complete retained streams remains a stopped observation. An unexpected
  failure leaves an incomplete directory and prevents a complete result.
  After the series supply the ordered authenticated stamps to
  `check(root, src, slots, commands, pin, stamps)`. The read-only path
  reconstructs measurements using pinned local reader bytes and runs no
  processes. Keep original paths and ambient objects intact for rechecking
  the meter overlays. It verifies tool settings recorded by the meter,
  recipes, public names, sources, roles, charges, translation and link
  checks, generated audit text, profile bytes, both output streams and
  the receipt chain. Keep independent supervision of actual command
  execution, timings and worker settings.

## Reading the comparison

Each receipt preserves per-target outcomes, declaration and source identities,
allowed support, raw stage references, wall seconds, resident peaks, output
bytes and sampled elaboration heartbeats where available. The sample filter
matches `framework_stress.profile_units`. An empty sample is unknown.
The pinned meter provides no disjoint per-pass CPU or separate proof-search
and kernel-only clock. CPU, load and preparation costs stay at their measured
scope. The outer ledger must include supervision, serialization, independent
reading and failed attempts.

Signed wall deltas always subtract the second named arm from the first,
independently of execution order. A positive B0 minus B1 delta means less
recorded B1 wall time. Ratios divide by positive B0 time. The report keeps
the B0a minus B0b series separate. A censored observation suppresses the
affected contrast. Family, role, hard-panel and full-panel timing views
overlap. Do not add them together. The observations yield no automatic
promotion, economic verdict, replay or acceptance credit. A decision also
needs the two independently reviewed full source ledgers with deduplicated
M and U, hidden helper and whole-module sensitivity, all preservation and
control gates, authenticated central replay and no missing or failed matches.
Trial overlays cannot inherit a central replay acknowledgment.

The standalone tests use synthetic clocks and targets, plus names from the
public policy. They exercise the report reader with a fake in-memory meter
and temporary byte streams. The [resolver fixture](b1_resolver.md) also
reconstructs all 20 command owners under an invented release.

~~~sh
python3 -IB -W error verification/deterministic/test_b1_panel.py -v
~~~
