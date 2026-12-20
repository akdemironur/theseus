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
