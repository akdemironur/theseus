# Deterministic verification research

Start with the [offline tutorial](tutorial/README.md). It verifies a
slice update from C++, diagnoses a false invariant at the store, then
links the same client to an edited implementation. The tutorial uses
the native importer and the project's pinned Lean toolchain.

The [development index](status.md) maps the fourteen phases, three
kernel theorems and seven required outcomes to their source and evidence.
Use the [phase selector](development/phases.md) for individual checks
or the [source package guide](packages/README.md) for independent
consumers. The [application map](applications/README.md) explains what
each of the eleven examples proves and what the user supplies.
The [B1 source inventory](b1_snapshot.md) binds the committed tree, public
client and measurement policy before any build.

## Launch record

Short commit IDs in the guides point to the corresponding source trees in
this repository. Archived measurements retain their original revision IDs.

To check the original ledgers, use the archived checkout at the exact
revisions recorded in each file. For a fresh comparison from this tree,
follow the [framework reproduction procedure](../../docs/FrameworkAcceptance.md).

The [versioned evidence map](baseline-policy.json) identifies three different revisions.
The published proofs are from `acb6d8c`, the continuation checker is pinned
to `e3d229e` and the launch checkout is `2340ec3`. The 2,660 verification
files were unchanged at launch. The 34 additions implement continuation and
recovery. `509b0b6` remains the older comparator. Its timings cannot serve
as measurements of launch.

The public continuation describes 32 serial and 34 successor stages with
775 successful jobs. Its **unrestricted check failed** at launch with exit
1 on machine identity. The physical memory recorded by Linux changed from
32,180,568,064 to 32,180,559,872 bytes. All other fields of the driver's
machine record agreed. Keep the original ledger, failed attempts, reader and
absolute paths intact. Reject coverage for all 66 stages. The original
ledger alone cannot establish the last 34. The only recovery selected here
is a clean launch run with the unchanged serial driver and its own check.
No proof or timing regression follows from this identity failure.

The public archives are useful for fixing the comparison. A separate
read-only inventory recovered the following denominators.

* Two historical arms with 54 rows each cover 27 targets in 21 tasks,
  first and repeat. The trial objects have no individual fresh replay.
* Three rounds of 39 callers provide 432 law binders. 425 have a projection
  in the audited dependency graph. Keep the [seven exceptions](reconcile.py)
  explicit. In the third round 39 automatic clients depend on interactive
  provider proofs.
* The 309 launch and 309 fixed framework replays have 856 and 2,144 module
  arguments. The earlier additional seed `71849361` contributes 96 cases
  and 678 arguments. It is permanently ineligible for unseen claims.
  Each of the two fresh aggregates checks its external imports and one
  representative. Retain all isolated case replays separately.
* The serial differential report in [COVERAGE.md](../../COVERAGE.md)
  supersedes older counts. Keep incomplete depth-first, coalesced and
  scheduled cases separate. The retired transfer and pilot numbers in
  earlier guides belong to their original rounds.

These are inventory observations. A stage can receive preservation credit
only after the matching unrestricted check. All engine results remain open.

## Policy before changing the engine

The [comparison manifest](panel/README.md) fixes the material families,
input classes, charges, budgets, direct B0/B1 schedule and strict impact
tests. The [experiment matrix](matrix/README.md) reserves the 14 phases,
three kernel theorems, seven positive outcomes and integrated workflow.
Both are pinned in the evidence map. A slot is a requirement. Bind it to a
concrete trial only after case selection, before constructing adapters.
One trial may inform several reports, always with one observation identity.
Do not combine independent trials or reuse timing runs as fresh proofs.

For preservation, the ordered plan and the unmoved driver's implementation
define the exact commands, environment, owner directories, stage-specific
checks, controls and logs. The map records a serial chain for recovery.
The historical map additionally describes the barriers on successor
work. Its generation leaves can overlap across the two fixed arms before
their reports. The journal also binds the isolated resolver and every leaf
to the actual build. Keep paired and chronological work serial. Retain
worker experiments as development evidence only.

Preserve the following existing boundaries on all applications.

| Existing mechanism | Obligations to keep |
|---|---|
| Automatic.Gate | Both guarded owner examples, zero charge and no right premise on skip, actual cost and state on execution, early return |
| Integral.Width, IntegralRead and IntegralMode | Both legal operand orders, signed intermediate bounds, wrap, casts, zero tests, exact output store and failure controls |
| Search | Dynamic positions, full MatchesAt equations, selected instantiations and changed operator rejection |
| Slots | Layout, capacity, Handles, Snapshot, array access and exact aliased identities for the three observers. Exchange needs its own proof |
| Surface, audit and coverage | Reachable types and bodies, hidden support, registrations and forwarding proofs. Invocation counts do not measure authorship |

## Offline reproduction

Run from the research checkout. Set `b0` to a **separate**, clean Git
checkout at the full launch revision in the map, with local history and
the pinned package repositories available. Use the toolchain, stack,
target, registry cache and dependency bootstrap in the
[acceptance guide](../../docs/FrameworkAcceptance.md). The original
checkout remains the infrastructure root for checking the published
continuation. No previous result directory is needed to start recovery.

```bash
set -euo pipefail
d=verification/deterministic
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
unset THESEUS THESEUS_PROJECT THESEUS_BASELINE LEAN_PATH LEAN_SRC_PATH
export CXX=g++ CLANGXX=clang++-22
work=$(mktemp -d "$(dirname "$PWD")/verification.XXXXXXXX")
python3 -I -B "$d/baseline.py" plan --source "$b0" > "$work/plan.json"
python3 -I -B -W error "$d/test_baseline.py"
python3 -I -B -W error "$d/panel/test_panel.py"
python3 -I -B -W error "$d/matrix/test_check.py"
python3 -I -B "$d/matrix/check.py" --expand > "$work/jobs.json"
python3 -I -B "$d/matrix/check.py" --check-expanded "$work/jobs.json"
```

Historical verification requires the original machine, paths and archived
launch record. The [published policy](baseline-policy.json) omits the workstation
directories and tool search path. It retains the source pins, stage budgets
and result digests. The historical reader checks both the original file
digest and the public fields before loading the original paths. Set
`archive` to the original record to reproduce that run. The public policy
alone supports the plan and new runs, without certifying an earlier run.
The unrestricted command below rechecks the old prefix and continuation.
An unsuccessful invocation preserves its log and receipt. It supplies no
verified manifest. Do not repair or resume that run.

```bash
python3 -I -B "$d/baseline.py" historical --launch-record "$archive" --source "$b0" --audit "$work/historical"
```

For a new run, use fresh external paths on a persistent volume with
sufficient space. Leave the driver and its locks in place. Run the
parallelism assessment on public development inputs before scheduling
campaigns. Keep this serial recovery isolated.

```bash
python3 -I -B "$d/baseline.py" run --source "$b0" --out "$work/serial"
python3 -I -B "$d/baseline.py" check --source "$b0" --out "$work/serial" --audit "$work/audit"
```

The launcher invokes `python3 -B scripts/framework_accept.py` in the
clean launch checkout. For an interrupted run owned by this experiment
only, replace `run` with `resume` using its exact original directory.
The pinned driver rechecks the prefix and records failed attempts.
Never edit a prefix or combine directories. A partial run earns no
completion. The separate reader requires the complete stage set, clean
exports, build and machine checks, independently reconstructed reports,
caller histories, controls, replay graphs and aggregate acknowledgements.
It verifies input identities against the original fixed draw table and
the published seed-specific source, spec and structure inventory without
regenerating a case. The first unrestricted check must succeed before
writing `verified.json`. The independent eight-draw and replay invocations
of `reverse_slices` are additional gates, outside those 66 stages.

To compare the original receipt against a later recheck in place, run

```bash
python3 -I -B "$d/baseline.py" check --source "$b0" --out "$work/serial" \
  --audit "$work/recheck" --against "$work/audit"
```

Keep the serial log, `ledger.json`, all stages, `attempt.json`,
`check.log`, `matched.json`, `generated.json` and `verified.json`.
Compare controls and raw rows before totals. The recheck adds no trial.
Any incompatible change invalidates the affected evidence. A final B1
build must have its own clean export, extended plan and independent check.
