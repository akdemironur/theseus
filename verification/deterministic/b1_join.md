# Normalization and shared continuations

Each matrix row compares six projected compilations. A cell gives
tokens in the selected input, then the whole per-slot source bill.
The full bill includes supporting sources, translations, proof
templates, tooling, links and reviews. The bills overlap.

## Normalization

[The input generator](b1_normalize.py) isolates the proof of adjacency
for the borrow case and both the step and its caller for scan. All arms
use the same target types. The scan still requires all thirteen original
obligations. Only the staged method uses `Measure.sound`.

| Case | Reduction | Validated sharing | Staged normalization |
|---|---:|---:|---:|
| Borrow | 1013 / 511504 | 1013 / 511506 | 1110 / 511616 |
| Scan | 1795 / 537865 | 1795 / 537867 | 1967 / 538100 |

Each cell below gives expression visits and actual representative reuses.
Reduction counts potential matches and submits the original expression.

| Root | Reduction | Validated sharing | Staged normalization |
|---|---:|---:|---:|
| Borrow | 9093 / 0 | 9093 / 376 | 8709 / 304 |
| Scan step | 13133 / 0 | 13133 / 407 | 7681 / 145 |
| Scan caller | 52092 / 0 | 52092 / 537 | 52092 / 537 |

Staging reduced visits within the step. It left the caller counts
unchanged and increased the input charge. The reader checks the
declaration, mode, bounds, scope counts, eligible keys, hits and actual
reuse separately. Controls include changed binders, reassigned
metavariables, collisions, indices, casts and unfinished goals.

## Joins

[The join generator](b1_join.py) checks branch coverage, application
counts and proof dependencies through installation. Only the typed
method may use the join packet.

| Site | Normalized direct | Named tail | Typed join |
|---|---:|---:|---:|
| Iterator | 4013 / 879131 | 4009 / 879128 | 3774 / 878896 |
| Owner gate | 160 / 677981 | 905 / 678707 | 1495 / 679297 |

The iterator example composes reserve and size at the header boundary.
Both growth and retention occur once. The direct proof uses the size
operation twice. The named proof uses `readSize` twice and the typed
proof once. The selected theorem must also feed `withSaved` through
`linkedSaved`. The control requires the actual receiver-first call.
This does not assert an adjacent reserve and size in the vector driver.

The gate example uses the selected operation twice, once at each guard.
Both operand orders must be available at both statements. A separate
module imports the program, logical correctness definition, execution
and event witness support. It establishes result 27, release and
rejection of 3 independently of the installed client. Other controls
cover changed events, incompatible handlers and a missing frame. In
this example the direct proof has the smallest source charge.

## Development evidence

The 45 projected modules passed elaboration and named replay with 126
assumption reports. The successful commands took 127.85 s, including
46.56 s for replay. These checks used Lean 4.37.1 with one thread,
235 s and 12,500,000 KiB per child. Timing excludes earlier attempts,
support preparation and translation. The gate used the prepared
`GuardMoveInput` with checked provenance. The driver requests native
emission and readback. These observations carry no acceptance timing
or default selection.

Exercise the [synthetic tests](test_b1_join.py) from the repository root.

```sh
python3 -IB -W error verification/deterministic/test_b1_join.py -v
```
