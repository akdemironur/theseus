# Continuing a frozen verification run

These tools are opt-in and concern acceptance evidence only. The
[original serial procedure](../../docs/FrameworkAcceptance.md) remains
available. The verification inputs come from Git revision
`527c5657f0aff3b2dd33bf4f2e20e8fc4098486f`. Use trusted local builds and
the same pinned Linux environment as the original procedure.

Run these commands in the original checkout with its Git history and
run directory. The reader checks every file in the original export and
the runner checks the ancestry of the recorded revision. A source copy
alone cannot resume a run. For a new run, use the
[clean reproduction procedure](../../docs/FrameworkAcceptance.md#start-and-resume).

## Freeze the reader

Make an independent export of the original driver and **all** its readers,
including archives of the transfer sources. Never import a Python reader
from an evidence directory. Use a private, new directory on a persistent
volume outside the working checkout. These commands run from the repository
root. `reader` must remain at its chosen absolute path.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
reader=$(mktemp -d "$(dirname "$PWD")/theseus-reader.XXXXXXXX")
git archive 527c5657f0aff3b2dd33bf4f2e20e8fc4098486f | tar -xf - -C "$reader"
chmod -R a-w "$reader"
python3 -I -B verification/continuation/test_predecessor.py "$reader"
```

The adapter checks the SHA-256 inventory of the whole export before
loading the driver. The original checker then validates the actual source
and generated product snapshots, dependencies, historical toolchain and
machine, attempt order, exit statuses, inputs, required logs and seals.
The compatibility manifest retains the ledger digest, effective commands
and original timings. Each historical stage depends conservatively on the
complete preceding prefix. A new ledger or a changed proof under an
unchanged statement cannot reuse that receipt. These local digests detect
drift. They do not authenticate an untrusted party's claimed execution.

## Choosing the boundary

Count successful stages in plan order. Keep every failed attempt, so the
count need not match a directory index. Set `out` to the original absolute
run path. Source, build and command identities depend on that path.

| Through | Successes | Permitted use |
| --- | ---: | --- |
| `differential` | 28 | Development pilots only, before either measurement arm |
| `stress` | 32 | Continue with independent generated proofs |
| `fresh` | 38 | Continue with generated proofs already checked serially |

Stop at a planned boundary using the original `--through` option. Resolve
any open interruption with the [original resume procedure](../../docs/FrameworkAcceptance.md#start-and-resume)
through that same stage. Check the prefix separately. For example, to
prepare the pilots after the differential run, use

```bash
(cd "$reader" && python3 -B scripts/framework_accept.py check "$out" --through differential)
```

A prefix check asserts only the completed stages. Never run two writers.
To use the original serial fallback on an unchanged prefix, run
`python3 -B scripts/framework_accept.py resume "$out"` followed by
`python3 -B scripts/framework_accept.py check "$out"` in the frozen
reader directory. A change to the original ledger makes any continuation
tied to its previous digest incompatible.

## Receipts and scheduling

A Linux supervisor retains the original and continuation locks while the
coordinator or any of its descendants are running. If the coordinator
exits abnormally, the supervisor waits for adopted children, including
serial commands in separate sessions, before allowing recovery. Each
worker inherits the open file description so another coordinator cannot start while that
worker is still writing. The coordinator alone publishes individual JSON
events with a flushed temporary file and a no-overwrite link. Each event
includes the previous digest. An attempt has a separate directory. Only
a complete checked result with an output seal counts as a success.
Resume validates committed work, records unfinished attempts and can
retry an invalid output and its dependent jobs. The original artifacts,
including partial failures, remain visible. An interrupted system may
lose recently written output on disk. A receipt alone cannot restore
that work, because the reader must also validate the files.

Jobs use one to six separate process groups. Each has private logs,
temporary files and regression storage. DAG predecessors must finish
successfully first. Linux memory and CPU admission uses host availability,
the cgroup v2 hierarchy, affinity, sampled group RSS, pressure and swap
activity. It reserves headroom for child jobs, reduces concurrency on
pressure and stops on critical pressure. After falling back to one slot,
the scheduler waits for five seconds of readings below the pressure
thresholds before reconsidering parallel admission. Swap movement is
counted from the most recent pressure indication or recovery. Another
spike restarts the wait. The checker verifies recorded transitions against
the measured job intervals. Sampled RSS can miss short peaks
or count shared pages twice. Per-child wait statistics supplement samples.
Only the designated coordinator may start worker groups. Its children
must keep their descendants in the same group and wait for them.

Small command and recovery controls run without a Lean build.

```bash
python3 -I -B verification/continuation/test_checkpoints.py "$reader"
python3 -I -B verification/continuation/test_pool.py
```

## What can run independently

After `stress`, the three launch proof seeds and the frozen proof
families may share the pool. Each seed keeps its original order and
internal concurrency limit. The five standalone drivers and eight
families of the selected driver have separate workspaces. Selected
trials retain their global ordinals, including which trials run controls.
Actual worker commands have their own logs. The merge identifies the
logical whole-driver command separately, validates all parts and runs
the original campaign checker. All three launch seeds must pass the
original combined report. The additional seed starts only after the
fixed campaigns pass. Generator workers use Linux `PR_SET_THP_DISABLE`
to request ordinary pages for their own process trees and reduce memory
compaction. Each logs `--base-pages` in its request. This setting never
changes host configuration, matched measurement arms or fresh replay. Later jobs consume the complete checked outputs.
Scientific timing comparisons still use the original serial arms.

Each generated replay case keeps its own checked inventory and independent
`leanchecker -v` process. A coordinator resolves the immutable Lake
path once, then invokes the original replay functions with a single
selector in each worker. Output paths and module namespaces are private.
The reader checks partial results against exact commands, source and
artifact digests, dependency graphs, logs and budget settings. It merges
all rows in the original plan order and runs the frozen complete reader.
A shared filename or byte-identical helper earns no replay credit.
The two aggregate roots still require isolated `leanchecker --fresh`.

Each additional capability group uses a separate copy of the clean
checkout, including builds and dependency repositories. The adapter
compares the copied inputs, uses private offline Cargo storage, checks
Lean search paths and revalidates sources, tool versions and proof objects.
It copies only locked sparse registry inputs and verifies crate archive
hashes against Cargo.lock. The step records `CARGO_HOME` for that copy and
`GIT_OPTIONAL_LOCKS=0`. The worker owns the process group. All selectors,
commands, expected native observations, axiom checks and Lean controls
come from the frozen plan. The independent reader reconstructs each
group without launching any stored commands.

These two controls use synthetic data and do not establish performance.

```bash
python3 -I -B verification/continuation/test_framework_replay_parts.py
python3 -I -B verification/continuation/test_framework_extension_parts.py "$reader"
```

## Development gates

The following pilot and production commands are proposed until a matching
run has passed its independent check. Start with the verified original
prefix above. For a new original run, use a clean checkout of 527c565
with the pinned packages and pass `--through differential` to the original
`run` command. Never use the later checkout as a replacement proof tree.
Run the commands below in the checkout containing this infrastructure.
Keep the original PATH, home, local toolchains and package registries.
The Python entry points use isolated mode and disable bytecode writes.
Choose new absolute output paths outside both checkouts and the original
evidence tree. The pilot, trials, receipts and logs must remain local.

```bash
set -euo pipefail
d=verification/continuation
for name in predecessor checkpoints framework_extension_parts dispatch runner benchmark generation
do
  python3 -I -B -W error "$d/test_$name.py" "$reader"
done
for name in pool schedule framework_replay_parts framework_selected_parts framework_groups
do
  python3 -I -B -W error "$d/test_$name.py"
done
python3 -I -B -W error "$d/devbench.py" test
work=$(mktemp -d "$(dirname "$out")/theseus-continuation.XXXXXXXX")
python3 -I -B "$d/campaign_bench.py" run "$reader" "$out" "$work/campaign" --workers 4
python3 -I -B "$d/campaign_bench.py" check "$reader" "$out" "$work/campaign"
for action in run check
do
  python3 -I -B "$d/benchmark.py" "$action" "$reader" "$out" "$work/replays" \
    --development "$work/campaign"
done
python3 -I -B "$d/devbench.py" run "$reader" "$out" "$work/selectors" --workers 2
python3 -I -B "$d/devbench.py" check "$reader" "$out" "$work/selectors"
```

The campaign pilot runs the original sixteen-family selection at
`20261218:0` and one original launch draw per family. It repeats both
arms with the worker page policy, splitting the framework selection.
Compare the combined serial jobs with the elapsed time for both new
arms **including** assembly. The pilot checks launch manifests and
framework proof inventories separately. It retains object digests,
semantic comparisons and observed native differences.

For an existing generation pilot at `bebc635`, pass
`--reference "$previous"` on both generation commands to reuse just
the two reference jobs. The reader requires the pinned implementation
inventory, same original prefix, original independent source and product
evidence, compatible host, matching recipes and complete job seals.
Those serial results keep their historical timings. Every worker
trial in the revised panel runs again. No production stage uses this option.

The replay pilot uses six case pairs from these development outputs. If
using a completed 38-stage prefix, the replay pilot can omit
`--development` and use the original completed campaigns. The ordinal changes in each private subset
are recorded in `panel.json`. The pilot compares the original serial
driver and the adapter with 1, 2, 4 and 6 requested slots. It reads back
the original evaluator controls, checks additional evidence mutations
and exercises a disposable restart. Each inspected module, graph,
source and object must match. The validated kernel lines are multisets.
Temporary directory names and resource measurements are local to each
attempt. The selector pilot invokes the original development CLI and
the isolated adapter with previously published development seeds. Its
comparison includes native records, generated source, control outcomes,
obligations, axiom logs and kernel module names. It reports object byte
differences separately. No pilot earns acceptance credit.

Finish the independent pilot checks and retain their results before
changing the original ledger. The pilots bind its exact digest. Resume
the original driver alone for all comparative measurements. If the
generated proof pilot or local resources rule out a gain, set
`boundary=fresh` to keep the original single-worker generated campaigns.
Skip the resume if the required prefix is already complete.

```bash
boundary=stress
(
  cd "$reader"
  python3 -B scripts/framework_accept.py resume "$out" --through "$boundary"
  python3 -B scripts/framework_accept.py check "$out" --through "$boundary"
)
```

## Successor protocol

Use worker counts supported by the local pilots. The default is one.
Each case keeps its original 240 s child limits. The outer scheduler
allows 540 s per case. It reserves 10 GiB for Mini and framed
reductions, 8 GiB for history, 4 GiB for FIFO, list and reference arrays
and 3 GiB otherwise. Admission tries the heavy reductions first. The
original order is retained at reconciliation. Extension groups have
7200 s and 5500 MiB per group. Campaign tasks have a 14400 s outer limit, with 10240 MiB
reserved for each full seed and 3584–9728 MiB for a family. An outer
RSS stop increases that task's reservation to at least 12288 MiB on
retry. A failure stops new starts while independent active tasks can
still finish and publish checked outputs. Additional watchdogs may stop an attempt. They cannot turn an
original failure into a proof. Leave at least 3 GiB free in addition to
worker reservations. Full copies of the detached source, Lean builds,
dependency repositories and private Cargo caches can require tens of
GiB of disk. Check free space before running. Nothing runs on a schedule.

```bash
case_workers=1
group_workers=1
campaign_workers=1
dest="$work/acceptance"
python3 -I -B "$d/runner.py" run "$out" "$dest" --reader "$reader" \
  --workers "$case_workers" --extension-workers "$group_workers" \
  --campaign-workers "$campaign_workers"
python3 -I -B "$d/runner.py" check "$out" "$dest" --reader "$reader"
```

The second command is mandatory. There is no prefix option in this
protocol. The checker takes both locks, loads the trusted original checker,
revalidates the entire prefix and reconstructs all remaining stages.
Both paths require 15 case groups (714 job receipts), two fresh
roots, ten extension groups and the final reports. With the private
resolver this takes 743 successful checkpoints for the 28 stages after
`fresh`. After `stress`, 34 stages remain and 775 successful checkpoints
are required, including six generated stages and 26 family jobs. `context.json` contains
the compatibility mapping and original ledger digest. The final
`summary-<head>.json` binds the complete mapping to an append-only journal
head. Keep the checker output and report digest outside the result tree.
A serial or pilot partial check can never establish successor acceptance.

After an interruption, first make sure old worker processes have
finished. This matters especially if the supervisor and coordinator both
died. Never remove a lock file to bypass a live owner. Then run the
following and repeat the unrestricted check.

```bash
python3 -I -B "$d/runner.py" resume "$out" "$dest" --reader "$reader" \
  --workers "$case_workers" --extension-workers "$group_workers" \
  --campaign-workers "$campaign_workers"
```

Use `--retry-invalid` on resume to record an invalidated job and retry
it and its affected descendants. Changes to the global context, sealed
failures, reader or journal chain abort the run. Preserve the old
directory. Restore the exact committed runner and its immutable inputs
or start a new continuation from independently revalidated historical
evidence. A successful restart retains the original per-attempt resource
measurements. Reuse never counts as a newly timed or newly replayed case.

The remaining graph has two independent sets of case leaves, each
depending on the corresponding checked campaign and the resolver. All cases for one
campaign precede its merge. The original aggregate command validates
those complete merges and runs the isolated fresh replay before any
more workers start. Each extension group depends on the original build,
CLI, ordinary checks and immutable registry inputs. The group retains
its original internal order. Tables follow all gates. The protocol
uses the original serial tables and supplementary data. Do not use the
sum of concurrent command times as elapsed time, or compare throughput
times with the matched serial measurement arms.
