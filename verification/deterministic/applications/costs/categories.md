# Which imported lines already have a reviewed category?

The [resolved graph](closure.md) reaches 1,417,105 unmarked Lean tokens.
The original application review covers 114,137 of them. Comparing other
public source maps on **exact file bytes and line numbers** adds a further
30,252 tokens from the Queue, Unique and two-library examples. Together
these two groups contain 85,954 mechanical tokens and 120,049 authored
tokens under the [interval policy](spans.md). The classification does
not tell us which declarations a proof actually needed.

## Selection

The [reader](attribute.py) starts with the pinned graph and uses each
project reader's own interval parser. It preserves the primary application
choice even when another ledger would assign a different category.
It records every proposed category. For example, the application review
charges [Queue mutation lines 80–86](../../../../Theseus/Library/Queue/Mutation.lean#L80)
as a domain lemma. Both other readers classify these 177 tokens as proof.
The original review has 321 such lines across ten files.

Outside that review, use the [view intervals](../../view-cost/sites.json)
and [substitution intervals](../../pair/substitution-cost/charges.py)
where the readers agree or there is only one claim. Nineteen complete
files add 20,338 tokens. The remaining uncontested intervals in 16
further files add 9,914. Reject claims on changed bytes. In particular,
24 paths in the [declaration inventory](../../../inventory.json) no
longer match. This reader never projects a nearby source line onto a
changed file.

| Unmarked Lean group | Lines | Tokens | Mechanical | Authored |
|---|---:|---:|---:|---:|
| Assigned application lines | 9,716 | 114,137 | 62,508 | 92,524 |
| Additional uncontested lines | 2,584 | 30,252 | 23,446 | 27,525 |
| Disputed additional lines | 301 | 4,744 | 2,086 or 4,744 | 4,744 |
| Declaration inventory alone | 15,288 | 277,979 | 253,994 | 277,979 |
| Traversal comparison alone | 126 | 1,490 | 1,144 | 1,490 |
| No primary category | 81,263 | 988,503 | Unknown | Unknown |
| Union | 109,278 | 1,417,105 | Open | Open |

The first two rows contribute to `assignedAndExtension`. The alternatives
for the disputed lines differ by 2,658 mechanical tokens. For example,
[Queue call lines 16–17](../../../../Theseus/Library/Queue/Calls.lean#L16)
are representation input in the view study and an adapter in the
declaration inventory. The latter's whole-declaration policy stays
separate. The [traversal study](../../traversals/README.md) includes
setup under adapter for the manual search comparison. Its contribution
also stays separate.

`byTask` counts classified lines reached by each expanded file scope.
These are overlapping scopes. Role and route assignments do not transfer
between studies. `files` records every contiguous interval in the 1,081
selected repository Lean files. The JSON keeps 30,858 generated tokens
in `assigned` for reconciliation with the original line map. A further
260,732 are marked in other repository files. The 232,673 external
translation tokens have no source category claims here. Together these
three amounts recover the 524,263 generated tokens in the graph.

## Which lines did the earlier studies select?

The complete-file calculation keeps setup, audit and control code even on
lines excluded from every comparison arm. The second calculation keeps the
same application review, then counts only extensions that the view or
substitution study selected in at least one arm. The `upstream` column
retains the view mask decision, substitution owner decision and traversal
arm decision per interval. Scoped roles from one study do not establish
actual use in another.

| Scope | Lines | Tokens | Mechanical | Authored |
|---|---:|---:|---:|---:|
| Additional uncontested lines | 2,584 | 30,252 | 23,446 | 27,525 |
| Selected by a view or substitution arm | 2,122 | 24,421 | 18,197 | 21,990 |
| Outside those arms | 462 | 5,831 | 5,249 | 5,535 |

Adding only the selected lines to the original review gives 80,705
mechanical and 114,514 authored tokens. `activeByTask` gives that
sensitivity for each import scope. Both complete and selected figures
remain available. Neither gives a matched effort reduction.

The `historicShared` flag intersects the original shared ledger with
exactly matching files. All 9,647 matching lines across 98 files fall
in the 988,503 tokens without a primary category. Their 127,795 tokens
remain in that total. We retain the earlier role without crediting new
shared use or assigning a mechanical cost.

[The supplement](support.md) now classifies all 183,885 tokens in new or
changed files in the unassigned group. It records a separate union so the
original category report remains directly comparable.

## Binding the report

[The reader](attribute.py) pins the complete graph shape and all charged
source hashes. The six files that the catalog only hashes retain their
names, roles and membership in this identity. For those files it recomputes
the hash and price from current bytes. It also checks the subtotal, the
full source-set digest and the exact input report's identity. This permits
a new price for a changed catalog test while rejecting a stale record,
a new executable edge or a silent change in category inputs. The measured
report digest still changes. Reusing the line review conveys no proof
reuse or execution credit.

## Check the partition

Use `out` from the [source count instructions](closure.md#reproduce-the-source-counts).

~~~sh
d=verification/deterministic/applications/costs
python3 -IB -W error "$d/attribute.py" "$out/closure.json" > "$out/categories.json"
python3 -IB -W error "$d/test_attribute.py" "$out/closure.json" "$out/categories.json"
sha256sum "$out/categories.json"
~~~

For the [measured checkout](../README.md#reproduce-the-source-inventory)
and the dependency report starting with `d0c8a103`, the category report has SHA256
`0d3823d367dcf4d156fea56a57cfa4c0fe1955a87bf23ef682eb62ebbc5d7670`.
The earlier category report had SHA256
`2d1d00dea758ea8257980a498bc964501ff9682024bb0b444ac7ebfba67e4698`.
[The second reader](reviewed.py) parses the five source ledgers directly,
including literal tables and range masks. [The checks](test_attribute.py)
reconstruct all 6,681 intervals and recompute every subtotal, including
the eleven task scopes, disagreements, whole files and alternatives.
They reject a changed task cost, stale assignment, suppressed dispute,
changed selection and a proof relabeled as an adapter with identical
mechanical and authored totals. The lexical tokenizer and input pins
are common to both calculations. Actual use, generation costs and
unassigned roles remain open.
