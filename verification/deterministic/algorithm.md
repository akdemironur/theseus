# Selected algorithm schemas and first match

`Theseus/Framework/Algorithm.lean` checks a complete materialized
function, exact operator lookups, record layouts, the ordered binder
telescope, local declaration paths and typed operand subtrees. A hole
includes its role, stable path, full expression and operation charge.
The expression retains the value category, conversions, argument order
and dispatch. `Checked` is structural. The cost equation and
`OrdinaryEval` for every ordinary continuation are additional obligations
in `Hole.Run`. The public algorithm proof supplies ownership, other
effects, permitted orders, cleanup and full-call cost.

The checker concerns these already selected declarations. It makes no
claim to resolve partial specializations, packs or dependent lookup.
`Checked.atHole` also needs the actual definition index. A name match
alone supplies no position. `Checked.applyAt` uses the selected expression
and a proved run at that exact operand.

## First match

`tests/framework/algorithms/SeekSchema.lean` expands both modes of the
public search range. The two local declarations are at `[0,0]` and
`[1,0]`. Four checked operators cover dereference, increment, equality
and inequality. The two records cover range fields and the cursor.
`recover` reconstructs the public dictionary from both expansions and
freshness evidence. `realize` applies the existing open traversal theorem
under the checked layout. It preserves the first absolute index,
including a miss at the end, caller frame and exact storage charge.

| Operand | Raw path | Object path | Extra object slots |
|---|---|---|---:|
| First endpoint | 0.0.0 | 0.0.0.0 | 0 |
| Last endpoint | 1.0.0 | 1.0.0.0 | 0 |
| Not at end | 2.0.0 | 2.0.0 | 2 |
| Current | 2.0.1.0.0 | 2.0.1.0.0 | 1 |
| Mismatch including current | 2.0.1 | 2.0.1 | 1 |
| Advance | 2.1.0.0 | 2.1.0.0 | 1 |
| Result conversion | 3.0 | 3.0 | 0 |

`SeekRuns` derives all seven laws. The mismatch already pays for the
read. Calling the end comparison on an empty suffix consumes two object
slots and skips the read. A hit consumes three and skips advancement.
A mismatch consumes four including advancement. Add four local slots
for the object mode. The raw mode consumes two local slots and no
additional operation slots. The operation judgments permit arbitrary
earlier padding and require the corresponding room.

`SeekInstances` checks signed and unsigned element types at capacities
2 and 4. In that order, object indices are 16 through 19 and raw indices
20 through 23 in `Search.library`. These indices are checked against the
actual selected declarations. `contract` transports the checks through
a public link. `access` applies the occurrence theorem to a genuinely
selected read under the strict interior guard.

## Focused reproduction

With existing search imports, compile `Theseus/Framework/Algorithm.lean`
with `-R .`. Use `tests/framework/algorithms` as the `-R` root for
`SeekSchema SeekRuns SeekInstances SeekIndices SeekControls SeekAudit`.
Use `lake env lean -j1` with module-relative outputs on `LEAN_PATH`
and the two audit helpers under `tests.framework`. Run
`lake env leanchecker -v` on those seven modules. The index display is
diagnostic. `position` proves every index. Controls cover omitted
operands, changed dispatch, comparison, conversion, record field,
captured names, extra costs, terminal cost, empty range, duplicates
and absent values. The audit forbids the old complete provider while
requiring the selected dictionary and shared traversal.
