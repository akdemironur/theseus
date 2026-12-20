# Continuing a frozen verification run

These tools are opt-in and concern acceptance evidence only. The
[original serial procedure](../../docs/FrameworkAcceptance.md) remains
available. The verification inputs come from Git revision
`527c5657f0aff3b2dd33bf4f2e20e8fc4098486f`. Use trusted local builds and
the same pinned Linux environment as the original procedure.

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

The boundary is exactly 38 successful stages through `fresh`. The
independent original check for that prefix is

```bash
(cd "$reader" && python3 -B scripts/framework_accept.py check "$out" --through fresh)
```

Here `out` is the absolute path to the original acceptance run. Its
checkout, command arguments and evidence refer to that path. A partial
check cannot certify the other 28 stages. A failed attempt at the next
stage stays in the ledger. Resolve an open interruption using the
[original resume procedure](../../docs/FrameworkAcceptance.md#start-and-resume)
with `--through fresh` before handing off. Do not run both writers.

To use the original serial fallback on an unchanged prefix, run
`python3 -B scripts/framework_accept.py resume "$out"` followed by
`python3 -B scripts/framework_accept.py check "$out"` in the frozen
reader directory. A change to the original ledger makes any continuation
tied to its previous digest incompatible.

## Receipts and scheduling

The Linux coordinator holds an exclusive lock. Each worker inherits the
open file description so another coordinator cannot start while that
worker is still writing. The parent alone publishes individual JSON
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
pressure and stops on critical pressure. Sampled RSS can miss short peaks
or count shared pages twice. Per-child wait statistics supplement samples.
Only the designated coordinator may start worker groups. Its children
must keep their descendants in the same group and wait for them.

Small command and recovery controls run without a Lean build.

```bash
python3 -I -B verification/continuation/test_checkpoints.py "$reader"
python3 -I -B verification/continuation/test_pool.py
```

## What can run independently

Each generated case keeps its own checked inventory and independent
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
with the pinned packages and pass `--through fresh` to the original
`run` command. Never use the later checkout as a replacement proof tree.
Run the commands below in the checkout containing this infrastructure.
Keep the original PATH, home, local toolchains and package registries.
The Python entry points use isolated mode and disable bytecode writes.
Choose new absolute output paths outside both checkouts and the original
evidence tree. The pilot, trials, receipts and logs must remain local.

```bash
set -euo pipefail
d=verification/continuation
for name in predecessor checkpoints framework_extension_parts dispatch runner benchmark
do
  python3 -I -B -W error "$d/test_$name.py" "$reader"
done
for name in pool schedule framework_replay_parts
do
  python3 -I -B -W error "$d/test_$name.py"
done
python3 -I -B -W error "$d/devbench.py" test
work=$(mktemp -d "$(dirname "$out")/theseus-continuation.XXXXXXXX")
python3 -I -B "$d/benchmark.py" run "$reader" "$out" "$work/replays"
python3 -I -B "$d/benchmark.py" check "$reader" "$out" "$work/replays"
python3 -I -B "$d/devbench.py" run "$reader" "$out" "$work/selectors" --workers 2
python3 -I -B "$d/devbench.py" check "$reader" "$out" "$work/selectors"
```

The replay pilot uses six pairs of development cases from the two
completed frozen campaigns. The ordinal changes in each private subset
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
differences separately. Neither pilot earns acceptance credit.

## Successor protocol

Use worker counts supported by the local pilots. The default is one.
Each case keeps its original 240 s child limits. The outer scheduler
allows 540 s and 3 GiB per case, and 7200 s and 5500 MiB per extension
group. Additional watchdogs may stop an attempt. They cannot turn an
original failure into a proof. Leave at least 3 GiB free in addition to
worker reservations. Full copies of the detached source, Lean builds,
dependency repositories and private Cargo caches can require tens of
GiB of disk. Check free space before running. Nothing runs on a schedule.

```bash
dest="$work/acceptance"
python3 -I -B "$d/runner.py" run "$out" "$dest" --reader "$reader" \
  --workers "$jobs" --extension-workers "$groups"
python3 -I -B "$d/runner.py" check "$out" "$dest" --reader "$reader"
```

The second command is mandatory. There is no prefix option in this
protocol. The checker takes both locks, loads the trusted original checker,
verifies all original evidence through stage 38, and reconstructs all 28
other stages. These include 15 case groups (714 job receipts), two fresh
roots, ten extension groups and the final reports. With the private
resolver this takes 743 successful checkpoints. `context.json` contains
the compatibility mapping and original ledger digest. The final
`summary-<head>.json` binds the complete mapping to an append-only journal
head. Keep the checker output and report digest outside the result tree.
A serial or pilot partial check can never establish successor acceptance.

After an interruption, first make sure old worker processes have
finished. Then run the following and repeat the unrestricted check.

```bash
python3 -I -B "$d/runner.py" resume "$out" "$dest" --reader "$reader" \
  --workers "$jobs" --extension-workers "$groups"
```

Use `--retry-invalid` on resume to record an invalidated job and retry
it and its affected descendants. Changes to the global context, sealed
failures, reader or journal chain abort the run. Preserve the old
directory. Restore the exact committed runner and its immutable inputs
or start a new continuation from independently revalidated historical
evidence. A successful restart retains the original per-attempt resource
measurements. Reuse never counts as a newly timed or newly replayed case.

The remaining graph has two independent sets of case leaves, each
depending on the original campaign and the resolver. All cases for one
campaign precede its merge. The original aggregate command validates
those complete merges and runs the isolated fresh replay before any
more workers start. Each extension group depends on the original build,
CLI, ordinary checks and immutable registry inputs. The group retains
its original internal order. Tables follow all gates. The protocol
uses the original serial tables and supplementary data. Do not use the
sum of concurrent command times as elapsed time, or compare throughput
times with the matched serial measurement arms.
