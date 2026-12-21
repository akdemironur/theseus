# Symbolic growth and active destruction

[Lifetime composition](lifetime.md) supplies the indexed ports.
`Theseus/Framework/LifetimeGrowth.lean` packages the outside resources,
live segment and ownership transformation in `IndexedCut`. Consecutive
cuts must agree on the intermediate port and ownership. `bind` composes
their words in order. `frame` retains arbitrary caller resources. The
client boundary uses `rule`. The physical outside condition protects
earlier blocks beyond the write support and the lexical suffix.

## Operation and exceptional boundary

`GrowthReplay.execute` in `GrowthOperation` proves a
`copy_and_grow` reply with its actual exit, memory, event sequence and
ownership. It uses the public `Rebuild.fill`, `commit`, `no_table` and
`Scan.Frame.dropTemp` cuts. `GrowthCases` follows all three alternatives.

| Path | Checked consequence |
|---|---|
| Table refused | No temporary vector is complete. The original survives, with exception 71 and charge 12. |
| Element refused at `i` | The first `i` elements have been copied. Temporary allocations are dead, the original is retained, and the exception stays live. Charge is `16 + 9*i + cost`, where `(cost,code)` is `(2,71)` or `(7,72)`. |
| Publication | The successful growth publishes new storage and invalidates old dynamic allocations. The input may be borrowed from the original. |

Under the stated nonsaturation bound the destruction counter increases
by `i` on element failure. A positive index refutes restoration of the old
budget. The event sequence is exact independently of that counter bound.
The controls forbid a dropped entry or a different ordered word.

`GrowthPrefix` consumes the exact live prefix, using key uniqueness and
the checked retirement step. `GrowthActive` proves entry to the
destructor, the empty prefix before table release, and the suffix.
`GrowthReplay.unwind` in `GrowthRollback` independently applies this construction at the
actual exceptional cursor, keeping the exception and original vector.
The operation proof still uses the existing drop cut. The new prefix
proof reaches the linked client via the destructor.

## Public link and checks

`GrowthProvider` supplies growth for push and reserve and a checked
destructor. `GrowthClient` applies the public client contract.
`GrowthReplay.verified` in `GrowthLink` proves the result and reclamation for the linked
`vector.cpp` program. `GrowthReplay.exactAnswer` in `GrowthWitness` adds an independent
reachability witness and characterizes outcomes as exactly normal 42.
The witness is forbidden in the universal proof.

Use the existing Mini and growth imports. Compile `LifetimeGrowth` under
the project root, with `tests.framework.KernelDeps` and
`tests.framework.AuditModules` available. With `tests/framework/lifetime`
as the `-R` root and a separate output directory on `LEAN_PATH`, use
`lake env lean -j1` on stems prefixed by `Growth` in this order.

1. `Operation Prefix Active Rollback Provider Client Link Witness Cases`
2. `Deps Closure`

Pass the resulting 12 module names to `lake env leanchecker -v`.
`GrowthDeps` checks each proof boundary and rejects dependence on the
old complete providers. `GrowthClosure` checks all imported declarations
from the operation, client and control modules. The focused checks do
not measure a change in campaign cost.
