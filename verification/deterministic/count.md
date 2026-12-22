# Counting with materialized iterators

The second [algorithm schema](algorithm.md) checks
[bounded::hit_count](../../examples/deterministic/count.hpp) against
the actual A import. `AlgorithmCount` fixes signed or unsigned elements,
raw pointers or `Position` objects, the reference parameters, key copy,
local count, operators, record fields and source subtrees.
[CountSelection](../../tests/framework/algorithms/CountSelection.lean)
checks all four overloads. It reads the iterator layout, parameter IDs
and local binding from the selected definitions. It resolves the
algorithm and three operator keys in the imported declaration table.
A [provider](../../Theseus/Framework/AlgorithmCount.lean) supplies those
keys, four proofs of direct dispatch and 20 named source positions. The [edited count proof](b1_count.md)
uses two additional labels when the counter is updated by assignment.
[The position reader](../../tests/framework/algorithms/CountSelection.lean)
follows structural paths in the body and operator definitions. It
requires nonempty expression labels. The raw iterator has no record
receiver, so the unused field comes from the object specialization of
the same scalar type. The proof still builds the expected operations
and checks the entire imported body. `AlgorithmRange` supplies the live
range and precise cursor states.

[The original table](../../tests/framework/algorithms/CountPositions.lean)
appears only in the test oracle. The reader recovers all 20 entries
for each specialization. The controls reject a missing expression and
an empty label, follow a moved label and distinguish a changed literal
or unary operator with unchanged positions.

Two [controls](../../tests/framework/algorithms/CountControls.lean)
separate dispatch from location. `abi` checks the selected keys against
the previous naming formulas for all four choices. `wrongPosition`
changes only the initializer position to the result position for the
signed object iterator. Acceptance would force the two distinct
locations at path `[0,0,0]` to coincide.

The single `Operations.traverse` induction counts all matches.
A hit changes the count and both branches advance the iterator. At
exit the first cursor equals the sentinel. The result counts matches
in the original initialized range. The range bound justifies each
signed increment. `AlgorithmInvocation` gives the public ownership
rule, including return of both iterators, unchanged searched data and
the frame. The only changed external cell is the current pointer.
`Operations.invoke` accounts for every permitted argument order.

| Start in `CountRuns` | Raw slots | Object slots |
|---|---:|---:|
| Empty | 2 | 3 |
| Duplicate | 2 | 12 |
| Absent | 2 | 6 |

These witnesses start at offset one. The keys include −7 and
4294967295. Separately, `CountExpressions` proves the four actual
specialization expressions selected in `bounded::instances` at
declaration index 13. Each covers six argument orders. The signed
input returns 3 and the unsigned input returns 2. Both raw calls use
two slots and both object calls use 15. These witnesses begin at the
selected expression with a proved incoming store. They cover the call
boundary only.

## One invocation through all four calls

[CountStack.reached](../../tests/framework/algorithms/CountReached.lean)
starts at a direct invocation of the selected `bounded::instances()`
with no arguments, an empty value stack and default memory. It returns
`unit` to the caller. All 48 new block IDs are expired. The original
scope and null entry survive. This header materializes the instances.
No claim depends on a call from `main`.

[CountStack](../../tests/framework/algorithms/CountStack.lean) executes
the ten declarations. Each of four pointer additions gives two possible
successors. [Silent.diamond](../../tests/framework/algorithms/CountPaths.lean)
checks both orders against the same destination. The obligations consume
39 steps to the first fork and 19, 25, 27 and 10 steps including the
fork instructions. A step with an unexpected successor or a rollback
observation fails the check. At the join, 14 live blocks and the null
entry occupy 15 slots.

| Call in source order | Array block | Written block | Reply before drop | New slots | Total slots |
|---|---:|---:|---:|---:|---:|
| `hit_count(i,j,2)` | 1 | 3 | 3 | 2 | 17 |
| `hit_count(u,v,1u)` | 2 | 5 | 2 | 2 | 19 |
| `hit_count(a,b,2)` | 1 | 8 | 3 | 15 | 34 |
| `hit_count(c,d,1u)` | 2 | 12 | 2 | 15 | 49 |

[Validation.locate?](../../tests/framework/algorithms/CountValidation.lean)
looks up both names in the current scopes, follows the record fields
where required and reads both pointers. It checks owner, type, bounds,
generation, active cells, input contents, integer range and room. The
application supplies the two expected lists and keys. It also states
the block numbers, lengths, costs and results to be proved. Each call
uses [the selected operand proof](../../tests/framework/algorithms/CountAtSite.lean)
and covers all six argument orders. Its indexed rule still requires
the borrow. The closed execution uses the provider's separate segment
theorem. Both use the same traversal.

Each `Round` records the reply, the cursor at the sentinel, the exact
cost and unchanged storage outside the cursor. [CountSeries.singleWrite](../../tests/framework/algorithms/CountSeries.lean)
recovers the whole next memory while leaving the written cell map
abstract. The four calls preserve both arrays. The 29-step cleanup
proof applies to arbitrary such maps. The conclusion includes both
an all-choices segment and a walk with an empty rollback word.
The proof supplies the cuts, step counts and order of composition.
The validator supports different lengths and subranges. The enclosing
invocation proof covers this particular header and initial state.

The [audit](../../tests/framework/algorithms/CountReachAudit.lean)
requires each of the four intermediate proofs and checks the two
dependency closures independently. It excludes the old standalone
stores and witnesses from both. Additional controls reject reordered
contents with the same total, coincident fields, a foreign sentinel
and a stale generation. With the first cursor set to its sentinel,
`noReplay` rejects its old range while accepting the next call.

## Selecting the overload at a call

[CountResolve](../../tests/framework/algorithms/CountResolve.lean)
reads the specialization key and three operand types from the caller.
It checks the parameter types and passing modes. All four results agree
with independent signature lookup and the complete checked expansion.
[Controls](../../tests/framework/algorithms/CountCallSelection.lean)
reject an ambiguous bare spelling, a crossed key and signature and a
path into an operand. The argument expressions take five locations from
the call and the two variable IDs from separate local declarations.
Expected casts, order, literal and types are checked against the actual
expression.

[The audit](../../tests/framework/algorithms/CountCallAudit.lean)
compares both endpoint types and checks direct proof references. It
excludes the old contract, invocation and witness proofs. The selector
closure excludes the reconstructed expression and the signature-based
dictionary. [Moved-source trials](../../fuzz/CountSites.md) additionally
use generated client calls and fresh translations.

## Reproduction

Make the generated [A import](pair/README.md) and the two dependency
helpers `tests.framework.{KernelDeps,AuditModules}` available. Compile
the shared `Theseus.Framework.Algorithm` module followed by stems with
the same prefix in this order.

1. `Count Range Operators Frame Branch Traversal Invocation Template`
2. Under `tests/framework/algorithms` as the `-R` root, compile
   `CountSelection CountPositions CountResolve CountRuns CountExpressions`
   then `CountControls CountCallSelection CountCallAudit CountAudit`.
3. Compile `CountPaths CountStack CountValidation CountAtSite CountSeries`
   followed by `CountReached CountReachAudit`. The last module imports
   both `CountAudit` and `CountReached`.

Inspect the precise source list with
`python3 -IB verification/deterministic/development/phases.py details 8 count --fresh`.
The provider check at `6cef2c9` matched a fresh translation of A byte
for byte and replayed the eight shared modules and five original test
modules in 22.03 seconds. The earlier nine-module check with installed shared proofs took
21.20 seconds on one worker. The seven additional modules for the enclosing
invocation passed named kernel checks. These observations use separate
development builds.

Use `lake env lean -j1` and explicit module-relative outputs on
`LEAN_PATH`. Use `lake env leanchecker -v` on the resulting modules.
The downstream audit checks actual source dependencies, all-choice
rules and the independence of reachability. Controls change a field,
comparison, conversion, capture, effect, overload, operand, order and
operator body. They also challenge the arithmetic and charge premises.
The interface assumes the specific materialized forms described here.
