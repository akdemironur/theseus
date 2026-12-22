# Third transfer selection

These are the first qualifying choices after the [third framework freeze](../../docs/FrameworkSnapshots.md#third-snapshot)
at `6b9d881`. This is a self-authored trial. The authors knew the prior
selections, their implementation proofs, the development examples and
the public operations available in the frozen engine. The headers,
observations and client sites were written for this trial. They do not
come from a blind external corpus. Each library disables copying. The
entire callable interface of each class is in scope.

| Subject | Difference from prior representations | Predictions for the fixed callers |
|---|---|---|
| [PairFold](array/spec.md) | An unmatched positive sample and a completed aggregate share an array. A full pair publishes a checked sum then clears its partial input. Zero closes a singleton. | [52](array/array_a.cpp) and [23](array/array_b.cpp) |
| [Gauge](dynamic/spec.md) | Distinct allocations can be replaced in either order. Either bank can be missing. A rejected reading leaves both identities unchanged. | [68](dynamic/dynamic_a.cpp) and [109](dynamic/dynamic_b.cpp) |
| [Interlock](lifetime/spec.md) | A new registration provisionally acquires before checking occupancy. Conflict revokes the existing right and retires the proposal. The object can then be used again. | [46](lifetime/lifetime_a.cpp) and [18](lifetime/lifetime_b.cpp) |
| [Channel aggregation](paired/spec.md) | Two independent registrations select full, degraded or absent service. The caller only uses public operations. | [19](paired/aggregate.cpp) |

The [receipt](selection.json) fixes 454 expanded files. These include
ordinary C++ inputs, models, predicates, individual result and inventory
predictions, contracts for implementation and client proofs, their
dependency requirements and one false answer control per case. All 39
cases are eligible with 39 different source files and 36 normalized
shapes. No subject was translated, run or submitted to Lean before this
selection. Author the entire proof plan before any such attempt.

Use the [same profile and limits](../../docs/FrameworkEvaluation.md).
Require successful allocations, a sufficient supply of slots and
exclusive access to each evolving owner. Array samples respect the
declared bound. The calls are sequenced. Read-only guards inspect live
objects and may skip a suffix. No pointer escapes, no selected operation
throws, and all closed results fit in the process exit byte. Require
agreement at both native optimization levels for GCC and Clang, exact
allocation and release identities by acquisition ordinal, complete
coalesced search and empty exit inventory. Keep each proof, observation,
link, witness and rejection stage in its own ledger.

## Reproduce the inputs

From the repository root with the third engine built, use an unused
directory and the pinned [toolchain](../../docs/FrameworkProtocol.md).

```bash
export THESEUS="$PWD/.lake/build/bin/theseus" LEAN_NUM_THREADS=1
export CXX=g++ CLANGXX=clang++-22
work=$(mktemp -d)
v=transfer/round3
python3 -B "$v/generators.py"
python3 -B "$v/generators.py" --replay paired 5
python3 -B "$v/inputs.py" "$work"
```

The [typed streams](../../fuzz/examples/transfer3.rs) reuse the earlier
tuple and shrink protocol with new histories, bounds and syntax. [Rendering](streams.py)
is separate from the [prediction functions](predictions.py). The checks
reconstructed the six [frozen draws](draws.json) per family at seed
83712517 and the lower and upper corners. Shrinking retains layout,
boundary and guard form. The 216 candidates passed the same domain and
shape checks. The header and fixed caller sources are stored here.
The receipts regenerate the generated files including their exact paths.

| Family | Draws plus corners | Shrink candidates | Shapes in the eight | Shapes with fixed clients |
|---|---:|---:|---:|---:|
| Array | 8 | 56 | 7 | 9 |
| Dynamic | 8 | 52 | 6 | 8 |
| Lifetime | 8 | 54 | 8 | 10 |
| Combined | 8 | 54 | 8 | 9 |
