# Read-only loop source costs

The [two three-line commands](../../../tests/framework/scalar-auto/Automatic.lean)
select the same imported definitions and prove the same contracts as
[the original pair](../../../tests/framework/scalar/README.md) at `2f1f61e`.
[Parity](../../../tests/framework/scalar-auto/Parity.lean) checks the earlier
types downstream. The automatic applications have **zero** lines of local
invariants, progress measures, proof scripts, lemma definitions and hints.

| Application | Manual file lines / tokens | Manual script lines / tokens | Command lines / tokens | Emitted lines / tokens |
|---|---:|---:|---:|---:|
| First value at least the key | 97 / 888 | 27 / 297 | 3 / 50 | 51 / 878 |
| Count equal | 63 / 520 | 27 / 240 | 3 / 30 | 50 / 583 |
| Count below | — | — | 3 / 43 | 50 / 583 |
| First strictly greater | — | — | 3 / 52 | 51 / 900 |
| Length only | — | — | 3 / 31 | 31 / 280 |
| Count unequal, three paths | — | — | 3 / 43 | 61 / 766 |

Manual scripts are included in the manual files. Each contains two
explicit loop and branch tactic applications, 30 and 20 tokens respectively
for search and counting. Other manual proof inputs are charged as follows.

| Manual component | Search lines / tokens | Count lines / tokens |
|---|---:|---:|
| Answer definition | 2 / 32 | in contract |
| Partition lemma | 19 / 156 | — |
| Signed half-difference lemma | 9 / 166 | — |
| Prefix extension lemma | — | 5 / 83 |
| Loop state record | 4 / 12 | — |
| Invariant including rank and slots | 5 / 83 | 5 / 63 |
| Argument layout | 2 / 28 | 2 / 28 |

The commands include definition selection, input predicate and expected
result. The two-command file has another 49 tokens for imports, shared opens,
namespaces and axiom reports. The four additional applications occupy two
files of 25 and 11 lines, 191 and 76 tokens. No manual comparisons were
measured for those four.

## Cost of sharing

| Direct Lean source | Physical lines | Tokens |
|---|---:|---:|
| Manual application pair | 160 | 1,408 |
| Automatic application pair | 18 | 129 |
| Common binding, range calls and tactics, orders, reads and returns | 990 | 12,210 |
| Syntax and plan decoding shared with mutable inference | 187 | 1,914 |
| Scalar data flow | 107 | 1,173 |
| Added mathematical laws | 93 | 1,033 |
| Added candidate construction and proof automation | 246 | 3,176 |
| Manual pair with support once | 1,150 | 13,618 |
| Automatic pair with support once | 1,641 | 19,635 |

The two applications save 1,279 tokens. Adding the 7,296 tokens of shared
inference increases the combined source by 6,017 tokens. The current
inventory charges both arms for rebuilding `RangeCall` and `RangeMode`
over `ScalarBind`. Previous measurements used prebuilt range rules.
Count `LoopSyntax` only once across scalar and mutable inference. This comparison
covers the listed files only. Both arms share the C++ input, translation
and prior logic. It excludes those dependencies, audit and caller tests,
downstream linking, compiled object sizes, timing and maintenance work.

The trace measures three emitted fragments per function, namely the layout,
loop annotation and theorem including options. The command also constructs
`selected`, `allowed`, `objective` and `spec` through Lean syntax quotations.
These four declarations per case have no textual trace and are excluded
from emitted text. The trace is neither a term-size measurement nor an
additional author charge.

The [plan decoder comparison](total.md) separates this revision from the original measurements.

## Read the inventory

Use the output directory printed by
[verify-auto.sh](../../../tests/framework/scalar-auto/verify-auto.sh)
as `out`. From the project root run

```sh
dir=verification/deterministic/scalar-cost
logs=("$out/Automatic.log" "$out/OtherLoops.log" "$out/ThreePaths.log")
python3 -IB "$dir/count.py" "${logs[@]}" > "$out/count.json"
python3 -IB "$dir/count.py" "${logs[@]}" --check "$out/count.json"
python3 -IB "$dir/test_count.py" "${logs[@]}"
```

The [reader](count.py) pins fifteen source files and three traces. It
partitions the active lines, counts lexical tokens using the existing
project meter and checks trace boundaries and root names. Blank and comment
lines contribute only to whole-file physical lengths. The four
[tests](test_count.py) include changed sources, duplicate and truncated
coverage, wrong trace identity, altered generation options and extra
output. The inventory measures the author surface. The proof checks and
[seven rejection controls](../../../tests/framework/scalar-auto/controls.sh)
run separately.
