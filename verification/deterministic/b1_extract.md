# Extracting a cell for an indexed write

[Two comparisons](b1_resolver.md) use the borrow and owner sites from
[ExtractionSites](../../tests/framework/plan/ExtractionSites.lean).
Each input proves the same assignment as the corresponding operation in
[Spatial](../../Theseus/Applications/Spatial.lean) and displays its indexed
rule at arbitrary code and stack. The proof takes the third resource,
retains the other two and uses a wand to restore the updated cell. The
audit requires the actual write, validity, framing and restoration proofs.
These are open rules. Neither site is a closed C++ client.

[Extraction](b1_extract.py) compares explicit focus to one registered rule
and `cpp_reserve`. The printed registry, selected occurrence and attempt
count identify the route even when two elaborated terms coincide.
[Structural replay](b1_structural.py) replaces the projection with deletion
of index 2 and checked links to the input, request and frame. It retains
the same value-level focus law. Direct and combinator inputs coincide at
each site and belong to separate comparisons.

## Checked projections

Each of eight serial development projections compiled `SplitInput`,
`SplitControl` and `SplitAudit`, then replayed the three named modules.
All 98 printed assumption reports matched. The input column counts all
lexical tokens in the measured module, including signatures and setup.
The last column charges the complete source set of each projection,
including shared prerequisites for each row. It must not be summed as
unique new work.

| Site | Method | Input | All sources |
|---|---|---:|---:|
| Borrow | Direct | 812 | 370530 |
| Borrow | Registered | 770 | 370428 |
| Owner | Direct | 826 | 370493 |
| Owner | Registered | 785 | 370392 |
| Borrow | Combinators | 812 | 373400 |
| Borrow | Checked deletion | 1133 | 373440 |
| Owner | Combinators | 826 | 373414 |
| Owner | Checked deletion | 1147 | 373454 |

The registered route saved 42 and 41 input tokens. Reification and the
link proofs cost an extra 321 input tokens at both sites. This single
deletion gives no evidence for promoting the checker on cost grounds.
The experiment does not cover long permutations.

Controls cover duplicate IDs, stale generations, a missing frame,
trailing and out-of-range deletions, linear reuse and duplicate providers
through an ordinary theorem and an opaque proof. The native-assumption
control modifies a copy of the inventory in memory. It introduces no
kernel axiom and does not exercise a contaminated compiled module.

Run `python3 -IB -W error verification/deterministic/test_b1_extract.py -v`
for the four process-free reader tests. Each adapter's `recipe` emits
three texts and the import order. The [projection driver](b1_projection.py)
defines the supervised commands and receipt checks for those slots.
The development projections supply no timing comparison or promotion.
