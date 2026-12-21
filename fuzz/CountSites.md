# Count at moved source positions

[The driver](count_sites.py) uses the locked Ephyra search generator's
input domain. A shape from 0 through 7 selects signed or unsigned cells,
capacity two or four and raw or record iterators. A byte supplies
two-bit cells. A query from 0 through 124 supplies a key from 0 through
4 and two ordered offsets within one array. The two local iterators are
distinct, the sentinel can be one past the end and the length fits in
`int`. Only the first iterator is modified. The oracle counts every
matching element up to the sentinel. It ignores the search answer.

The driver adds one to eight leading blank lines, indents the comparison
and shifts all four materialization calls. The native importer must
reject the previous translation without changing it. The driver imports
the edited header and client and checks both for freshness. The same
[provider selection](../tests/framework/algorithms/CountSelection.lean),
[call selection](../tests/framework/algorithms/CountResolve.lean) and
[link proof](CountLinked.lean) compile unchanged. The link proof checks
the actual call under `main`'s return, lookup in both tables,
`Header.Linked`, program order, the complete selected definition and its
contract. It rejects imports of the separate witnesses and test oracles.

The public rule starts at the call. It requires the incoming range,
phase and evaluations of the three operands. Construction of the
array, cursor binding and final cleanup in `main` are outside that
theorem. A separate execution check compares four native outcomes,
the fixed model and the complete coalesced result set. Only the test
driver reads the expected answer. The Lean proofs receive no execution
results.

## Run a focused test

From the repository root, use the installed project objects and the
project's usual compilers. Set `out` to a new external directory whose
parent already exists.

```sh
cargo build --manifest-path fuzz/Cargo.toml --locked --example proofs
export THESEUS="$PWD/.lake/build/bin/theseus"
python3 -B fuzz/test_count_sites.py
python3 -B fuzz/count_sites.py --edge 6 --out "$out"
```

Use a separate directory with `--draw` in place of `--edge 6` for
seeded cases. Set `EPHYRA_TESTS` and `EPHYRA_SEED` explicitly. Use
`--case SHAPE CELLS QUERY` for a single saved input. Preserve the
failure stage and iterator kind when trying candidates from
`fuzz/target/debug/examples/proofs shrink search SHAPE CELLS QUERY`.
The four generator tests cover invalid inputs, eight fixed shapes and
65 valid shrink candidates. Each `case-N/record.json` gives the input,
source digests, commands, assumption counts, named module replay and
execution comparison. A partial record retains the failing stage.

Edge 6 returned one on four unsigned cells. Draw `47308561:0` used an
unsigned record iterator over offsets one to two and returned zero.
Edge 2 used a signed raw iterator over offsets one to four and returned
three. The first two checks preceded moving the unused filename helper
from the selector to the test oracle. Each check produced 14 assumption
reports and five named replay acknowledgements. These results cover
this materialized template with unchanged occurrence paths.
