# Candidate deletion on selected loops

Use the [recurrence inputs](recurrence.md) and their original declaration
occurrences. The inference path in `Theseus/Framework/Invariant*.lean`
is opt-in. It infers the mathematical conjunction and rank. The examples
supply the binding, legality of the small probe trace, physical layouts,
effects and caller bridges explicitly.

| Call | Atoms tried | Retained | Ranks tried | Selected measure | Curve coefficient |
|---|---:|---:|---:|---|---:|
| `series` | 35 | 5 | 5 | remaining distance | −4 |
| `reverse_checksum` | 37 | 7 | 5 | remaining chain length | 1 |

The coefficient `c` appears in `2*d*y = a*x*x + c*x` over integers.
The source order determines the intercept used by the universal check.
The chain also retains the length split and
`todo.reverse ++ done = original.reverse` with actual node identities.
The measure decreases on the body. The exact slot equations come from
the physical proof.

## Selection and rejection

`pool` enumerates bounds, shape and endpoint candidates, linear
relations and then curves. Variable order follows the selected source.
Coefficients start at zero, then positive and negative magnitudes up
to four, then source literals in evaluation order with duplicates
removed. The caps are 128 atoms and 32 ranks. `describe` prints each
decision. A four-step prefix can refute candidates. `Supported` and
`witness` require reachability for that use. `shrinking` proves
deletion is monotone. An unrefuted candidate still needs induction.

`cpp_select% (Invariant.infer old (d := scalarTask) rfl scalarSafe)`
returns a result indexed by the exact source loop. The other example
uses `updated`. `certified` checks permitted conjunctions and rank.
`Laws.start` and `Replay.advance` prove initialization, preservation
and decrease. The applications separately show the exit equations and
safety of every runtime operation. Missing core facts, an unsupported
survivor, a missing rank or truncated enumeration leave obligations
for the explicit `Plan.run` path.

## Focused reproduction

With the project libraries and the recurrence fixture objects in scope,
compile `Invariant`, `InvariantProof` and `InvariantReplay` under
`Theseus/Framework` using the project toolchain and `-R .`. Place
`tests.framework.KernelDeps` and `tests.framework.AuditModules` on the
module path. In `tests/framework/synthesis` use that directory as the
`-R` root and compile `InvariantCases`, `InvariantSeries`, `InvariantList`,
`InvariantControls` and `InvariantAudit` in this order. Use
`lake env lean -j1` with explicit module-relative outputs on `LEAN_PATH`
and `lake env leanchecker -v` with the eight module names.

Both `invocation` proofs require the new traversal, site and step
proofs. The dependency audit forbids both old traversals and calls.
The control `physical` shows the odd input 3 returns 8. The final
counter is 4 and refutes the exact-limit conjecture. Further controls
cover initiation, preservation, reversed order, stalled ranks, missing
shape, changed stride, stale position, aliased locals, a smaller budget
and a weaker conjunction checked again. These two cases do not measure
a six-loop comparison or infer physical permissions.
