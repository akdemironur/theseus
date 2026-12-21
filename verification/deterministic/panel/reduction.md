# Four local reductions on the fixed panel

The [reader](reduction.py) selects seven existing links from
[direct-v1.json](direct-v1.json). Its two queue claims use the same task
ID. Its two search clients use the same open theorem. The table counts
each source line once within a column, including shared helpers. It
compares the source at `3ad4f14` with the changed modules. Current
declaration ranges and use come from [Ranges.lean](../../Ranges.lean).
The old intervals are explicit in `SITES` and the reader compares the
theorem headers. Counts include statement text in both columns.

| Scope | Selected tokens before | After | Whole files before | After |
|---|---:|---:|---:|---:|
| Queue body | 866 | 836 | 1,255 | 1,225 |
| IntList body | 1,504 | 1,335 | 2,214 | 2,045 |
| Ring clients | 1,658 | 1,545 | 1,852 | 1,696 |
| Search clients | 664 | 347 | 1,164 | 847 |
| **Union** | **4,692** | **4,063** | **6,485** | **5,813** |

These are local differences of 629 and 672 tokens. The selected lines
fall from 320 to 291 nonempty lines after comment removal. All modified
theorem ranges count as proof, and both new helpers count as adapters.
The macro module is charged in full. Proof and adapter tokens contribute
equally to mechanical and authored work under the existing policy.
Even if the macro savings are set to zero, the three Ring read proofs
save 55 tokens. Removing unused section variables accounts for another
43 only in whole files. The [eleven-row inventory](../applications/costs/README.md)
covers the other three families, which save 516 tokens in both columns.

* [Queue](../../../Theseus/Applications/QueueActions.lean) specializes
  `projection` for the selected value and reference arguments. Both
  `Bounded.implementation` and `Bounded.certified` reach all four changed
  paths and both helpers. Their links cover the sequential caller and the
  parallel queue. The two helpers cost 90 tokens against 120 removed.
* [IntList](../../../Theseus/Applications/ChainTurn.lean) selects the
  inner binder from the imported body. Reserved and initialized blocks
  use different evidence. After updating the head, the proof transports
  the held node once into the current environment. The reader requires
  the stable loop, method, local-pointer and separate silent trace facts.
* [Ring](../../../Theseus/Applications/CircularMode.lean) shares syntax for
  the contract and operation projections across 22 ordered alternatives.
  Both original clients import this module. The window client also uses
  [three receiver reads](../../../Theseus/Applications/CircularRead.lean)
  that project fields directly. The weighted client reaches none of those
  three reads.
* [Search](../../../Theseus/Applications/SeekClient/Calls.lean) uses
  `bindings` for both lookups and passes the spatial frame intact after
  extracting the pure result. The existing cleanup proof also reaches
  `bindings`. Both pointer and cursor links use `SeekClient.verify`.
  Required dependencies include framing, split, join, grant and collect.

## Inspect the current graph

Use an installed project with these modules compiled from the current
sources. The reference source must be available in local Git. In Bash,
set `out` to an external directory. If working with locally prepared
objects, put the complete project object root ahead of the installed
search path.

~~~bash
set -eu
s=verification/deterministic/panel
python3 -IB "$s/reduction.py" --query > "$out/Query.lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
LEAN_NUM_THREADS=1 lean -j1 --stdin < "$out/Query.lean" > "$out/query.out"
python3 -IB "$s/reduction.py" --read "$out/query.out" > "$out/summary.json"
python3 -IB -W error "$s/test_reduction.py" "$out/query.out"
~~~

The development observation used 39 incremental project objects and
the installed dependencies. Fifteen assumption reports named only
`propext`, `Classical.choice` and `Quot.sound`. The query visited 9,215
declarations. The [tests](test_reduction.py) cover incomplete reports,
changed assumptions, missing helpers, a broken link, truncated ranges,
lost proof dependencies and a client using the implementation.

This comparison measures only the changed locations and the five files.
The reader assumes the input objects correspond to the listed sources.
It checks current use and selected obligations. It cannot authenticate a
supplied transcript or infer the full price of every other reachable
declaration. Full-panel impact, independent trials and promotion remain
open.
