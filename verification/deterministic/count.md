# Counting with materialized iterators

The second [algorithm schema](algorithm.md) checks
[bounded::hit_count](../../examples/deterministic/count.hpp) against
the actual A import. `AlgorithmCount` fixes signed or unsigned elements,
raw pointers or `Position` objects, the reference parameters, key copy,
local count, operators, record fields and source subtrees.
`CountSelection` extracts and checks all four selected overloads.
`AlgorithmRange` supplies the live range and precise cursor states.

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

## Reproduction

Make the generated [A import](pair/README.md) and the two dependency
helpers `tests.framework.{KernelDeps,AuditModules}` available. Compile
the shared `Theseus.Framework.Algorithm` module followed by stems with
the same prefix in this order.

1. `Count Range Operators Frame Branch Traversal Invocation Template`
2. Under `tests/framework/algorithms` as the `-R` root, compile
   `CountSelection CountRuns CountExpressions CountControls CountAudit`.

Use `lake env lean -j1` and explicit module-relative outputs on
`LEAN_PATH`. Use `lake env leanchecker -v` on the resulting modules.
The downstream audit checks actual source dependencies, all-choice
rules and the independence of reachability. Controls change a field,
comparison, conversion, capture, effect, overload, operand, order and
operator body. They also challenge the arithmetic and charge premises.
The interface assumes the specific materialized forms described here.
