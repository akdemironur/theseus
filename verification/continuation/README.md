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
