# Additional B0 reverse checks

Run these two serial gates after [the unrestricted serial check](../README.md)
has written `$work/audit/verified.json`. Keep the same `b0` launch checkout,
serial directory and audit. Use a new external output directory on a
persistent volume and keep the worker pool idle.

```bash
d=verification/deterministic/reverse
python3 -I -B -W error "$d/test_gates.py"
args=(--source "$b0" --baseline "$work/serial" --audit "$work/audit" --out "$work/reverse")
python3 -I -B "$d/gates.py" run "${args[@]}"
python3 -I -B "$d/gates.py" check "${args[@]}"
```

Both commands take the serial lock and check the launch inventory, ledger,
unrestricted check receipt and log, verified gate list, reconciliation files,
isolated `current` sources, machine and `current-build` executable. The
supplement uses the two gate IDs from [baseline-policy.json](../baseline-policy.json). The
launch driver's `Step` runs each command in `serial/current` with separate
empty Cargo targets, temporary and regression directories. It sets `THESEUS`
to the accepted CLI copy, uses one Lean thread, and preserves the original
four compiler and optimization combinations. Both commands use

```bash
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential reverse_slices -- --exact --nocapture
```

| Gate | Ephyra overrides | Random draws | Explicit replays | Total comparisons | Native observations |
| --- | --- | ---: | ---: | ---: | ---: |
| `reverse_slices-8` | `EPHYRA_SEED=20261218 EPHYRA_TESTS=8` | 8 | 0 | 18 | 72 |
| `reverse_slices-replay` | `EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0` | 0 | 1 | 11 | 44 |

[The Rust test](../../../fuzz/tests/differential.rs#L3284) also runs six
boundaries and two positive and negative control pairs on each invocation.
The replay must report zero random tests and a passing replay point.
`check` reopens the command records, Cargo executables and logs, recomputes
the fixed trace and search counts, and compares the sealed reports. It
only probes tool versions and the release plan. The native counts follow
from four required observations per completed comparison. Node cutoffs
remain separate from complete sets. These observations give no proof,
transfer or speedup credit. Keep failed attempts in place and use a new
output directory for any rerun.
