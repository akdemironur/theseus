# Measuring case-local replay

This opt-in Linux experiment measures the throughput of independent
kernel replays. It makes no claim about faster proof construction. Its input
is a public development draw. No acceptance ledger, predecessor lock or
specific serial prefix is read. The known draw stays outside transfer,
noise and acceptance counts.

Use the pinned workstation tools from [the acceptance guide](../../../docs/FrameworkAcceptance.md).
Run the following from the checkout containing this directory with no
measurement, campaign or other substantial load on the host. Reserve at
least 8 GiB free on a persistent volume outside the checkout for the
private copy and replay outputs. Regenerating the fixtures requires
additional space for a separate checkout and its build. Supply fresh
absolute output paths without symlink components. Keep them in place.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
unset THESEUS_PROJECT THESEUS_BASELINE LEAN_PATH LEAN_SRC_PATH
d=verification/deterministic/pilot
python3 -I -B "$d/run.py" plan
python3 -I -B -W error "$d/test.py" -v
work=$(mktemp -d "$(dirname "$PWD")/theseus-pilot.XXXXXXXX")
```

For the existing published development outputs set `development` to
`campaign_bench-02`. The reader checks the pinned journal chain and the
two complete job seals for `sample-seed` and `sample`. It uses their
generated artifacts only. Their historical measurements earn no credit.

```bash
for action in run check
do
  python3 -I -B "$d/run.py" "$action" "$work/pilot" --development "$development"
done
```

Alternatively reproduce both input arms offline using a local Git clone,
the pinned dependency repositories already in `.lake/packages`, and the
locked Cargo registry cache. These commands build the original verification
sources at `527c565` in a separate checkout. The generator uses
`EPHYRA_SEED=20261218 EPHYRA_TESTS=1` for the launch driver and
`--frozen --point 20261218:0` for the framework. Both report checks
must pass before the pilot. This sequence does not run the predecessor.

```bash
python3 -I -B "$d/run.py" generate "$work/fixtures"
for action in run check
do
  python3 -I -B "$d/run.py" "$action" "$work/regenerated" --generated "$work/fixtures"
done
```

## Denominators and barriers

The six original paired families are guard, queue, dynamic, list, ring
and mini. The pilot preserves their matching source, specification and
structure checks and original ordinals in `panel/panel.json`. It replays
six launch cases from that panel and all sixteen framework families from
the six complete development groups. This supplements the original twelve
with exactly ten more generated cases. The 23rd job checks the public
`payment.cpp` combination of Unique and Bonus through Credit, Owner,
Remit, RemitLink, RemitWitness and RemitExact. The static application has
its own module inventory and CLI. It never enters a generated group.

One coordinator holds an exclusive lease. Generation checks, the immutable
copy of the build and Lake search path resolution precede the serial
reference. Each generated reference group runs the original unfiltered
`framework_replay.py cases`. Worker jobs then run the same frozen case
function for one selector and use a private directory for staged objects,
logs, temporary files and regression storage. Every arm requires the exact
same positive objects, selection, definition and result records, original
controls, direct graph and kernel acknowledgements as the serial arm.
Generation verdicts and controls are inputs, never new control runs.
The coordinator verifies the merged reports in manifest order with the
original full-group reader before proceeding.

After the last batch the released recovery exercise runs on a separate
three-case workspace. It invalidates a damaged artifact, interrupts one
request and checks that only those two cases are retried. A second read
validates all three without rerunning them. The selected arm's seven
complete generated reports feed one isolated `framework_replay.py fresh`.
This checks the external import union and one representative from an empty
environment. It confers no individual fresh credit on the other cases.
The two 309-row requirement flags belong to the full acceptance campaign.

## Limits and evidence

The ceilings are 1, 2, 4 and 6 in order. The released admission controller
reserves at least 3072 MiB beyond live allocations, accounts for cgroups,
available CPUs and swap activity and throttles during pressure. The
initial per-case reservation is the larger of the family allowance and
125% of the observed serial child peak plus 128 MiB. Original one-thread
240 s child, 540 s job and 1800 s fresh child limits apply. The process
pool samples process groups every 80 ms. Sampled peak RSS may double
count shared mappings or omit peaks between samples. The independent
reader also checks exit costs. Resource pressure, an I/O full or some
10-second average of at least 5% or 10% respectively, less than 4 GiB of
disk headroom, inadmissible concurrency or declining cases per elapsed
second stops expansion. The throughput interval includes dispatch,
validation and merge, excluding the second read. Failures stop the run.
Preserve that directory for diagnosis. Use a new directory after repair.
Only the disposable recovery experiment reuses jobs here.

Each `children.json` records the actual Lean tools after executable
resolution on the pinned search path, their command lines, process group,
PID, log, path, exit and monotonic timestamps. The overlap check uses the
interval from observing the executed image through the last live
nonblocking wait. It excludes setup and exit polling slack. It requires
two successful kernel commands on different workers in one batch. If the
full sample lacks overlap the only permitted smaller pair is the public
scalar reference and branch. That extra demonstration cannot change the
selected ceiling. A missing overlap is an error.

The independent check recomputes `summary.json`, including the overlap
witness, decisions and stop reason, worker resources, generation seals,
serial and parallel verdicts, aggregate, controls and stage costs. It
requires the same immutable inputs, reader bytes, tools and machine.
The recorded revision must still be an ancestor. Preserve the original
checkout for rechecking when reader code changes.

The stage report counts module arguments separately from multi-role
commands and gives pairwise direct external import intersections by name.
A shared import name alone gives no permission to share environments.
The separate public reference probes keep original module scopes and
record the pinned Lean profiler's self times, raw logs, output bytes,
empty startup, import-only costs and one unprofiled repeat. Import time
includes extension initialization. The two audit-prefix runs isolate the
additional traversal with its command elaboration. Audit text generation
is timed separately and matched byte-for-byte to the original input.
Parsing, process startup, garbage collection and unreported or rounded
self times can remain inseparable. Signed probe differences are
descriptive and may be negative. No empty, partial, instrumented or
import-only probe counts as a successful verification.

## Launch development observation

This is a scheduling decision for this host. The 23 jobs and 137 module
arguments passed the serial and single-worker checks. The original serial
path took 224.964 s, with 224.138 CPU s and 8,663,716 KiB child peak. One
worker plus merge took 223.504 s for 0.103 jobs/s, 220.929 worker CPU s
and a sampled peak of 8,699,400 KiB. The pool recorded memory pressure
twice during the single-worker batch. Swap counters did not change and
free disk remained above 124 GiB. Stop at **one** for this full mix.
The 2, 4 and 6 worker full arms have no observations or throughput claims.

The prespecified small pair succeeded with two workers, 14.719 worker
CPU s, 7.450 s in the pool and 2,467,424 KiB sampled peak. Independent
readback verified the following simultaneous kernel windows in monotonic
nanoseconds. The lower bound on overlap was 7,103,453,042 ns.

| Case | Worker | leanchecker PID | Executable observed | Last live poll |
|---|---:|---:|---:|---:|
| scalar.000-reference | 1619 | 1646 | 1154981279981 | 1162108494780 |
| scalar.001-branch | 1620 | 1647 | 1154981838276 | 1162085291318 |

One interrupted job and one invalidated artifact led to exactly two
additional attempts on the three-job recovery exercise. The seven merged
groups accounted for 22 generated cases. The combined payment case has
its own inventory. The serial index contains 46 commands and 274 module
arguments across inventory and replay. On the public scalar example the
profiled body took 0.603 s, imports 0.402 s and the empty probe 0.126 s.
The profiler difference was +0.025 s. Adding audit traversal to the
helpers cost 5.571 s in the paired probes. These descriptive probes leave
import initialization and some elaboration inseparable.

This development batch was run from the launch tree plus the pilot files
in this directory. The implementation seal in its context is authoritative.
The independent check exited zero. Preserve the scheduling result for
these jobs only. A later final checkout still needs independent acceptance.
