# Second selection

These are self-authored applications selected after the
[second freeze](../../docs/FrameworkSnapshots.md#second-snapshot) at `df32bcf`.
The authors knew the development corpus and first selection. Each
category retains its first qualifying candidate. No C++ execution,
translation or proof attempt on these sources preceded this ledger.

| New header and policy | Fixed callers and expected returns |
|---|---|
| [BandLatch](array/spec.md) routes writes to one of two lanes. An override masks subsequent changes to the base until cleared. | [Clear](array/array_a.cpp) 10, [two receivers](array/array_b.cpp) 9 |
| [Echo](dynamic/spec.md) consumes adjacent equal samples. An unequal sample mutates a live integer in place. | [Reacquire](dynamic/dynamic_a.cpp) 73, [two identities](dynamic/dynamic_b.cpp) 94 |
| [Deposit](lifetime/spec.md) always acquires a provisional holding. A rejected update retires the proposal and retains the exact prior allocation. | [Rollback](lifetime/lifetime_a.cpp) 57, [replacement](lifetime/lifetime_b.cpp) 83 |
| [Pricing](paired/spec.md) removes a promotional override only with a funded deposit. | [Revised quote](paired/quote.cpp) 55 |

The array has independent destinations and a dependent read. It keeps
neither a cursor nor the previous maximum. Echo makes mutation and
retirement decisions from the current payload. It can change the key of
the next cancellation without changing the live allocation. Deposit has
to prove resource recovery on a rejected, already allocated proposal.
Pricing has no access to the underlying storage of either object.

## Denominator

The [selection](selection.json) covers 454 expanded files, including
the case manifest. Each of four [streams](../../fuzz/examples/transfer2.rs)
has six draws from seed 83712509 and the two domain corners. This adds
32 callers to the seven independent ones above. There are 39 distinct
programs and 36 distinct bodies after normalizing local names, integer
literals and layout. The [draws](draws.json) select construction order,
history, tests, value and source spelling. The [renderer](streams.py)
receives no results. Separate [predictions](predictions.py) use
per-receiver histories and zero-based acquisition ordinals. The traces
include release order on early returns. The terminal allocation boundary
must be empty.

All programs are eligible on the pinned LP64 C++20 target under the
existing availability, successful allocation and finite slot assumptions.
Signed values are in range. Reads follow initialization, calls are
sequenced, operands do not interfere, receivers cannot alias and no
pointer escapes. There are no exceptions on the selected executions.
All outcomes fit in an exit byte. Require both native compilers at both
optimization levels, exact fixed and complete coalesced results, and
the predicted lifetime observations.

Each body must supply one realization for the complete declared
interface including cleanup. Charge all representation laws and proof
helpers as interactive. Each independent open caller must use only
public premises and a single invocation. Require separate header and
program imports, the actual link, universal normal result, reachability
and a control asking for one more than the specified answer. Keep the
wrong result as an explicit equality at the return site.

## Reproduce the inputs

Run from a built checkout. These commands do not execute any selected
program or proof. Use a fresh directory and keep it for the proof plan.

```sh
set -eu
export LEAN_NUM_THREADS=1 CXX=g++ CLANGXX=clang++-22
v=transfer/round2
work=$(mktemp -d)
python3 -B "$v/generators.py"
python3 -B "$v/generators.py" --replay paired 5
python3 -B "$v/inputs.py" "$work"
```

The generator check also replays each seeded point, checks both corners
and checks 265 smaller tuples that retain the chosen structure.
