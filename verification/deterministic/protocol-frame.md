# Main's frame at the first release

[First.prepare](../../tests/framework/protocol/ProtocolFrame.lean) uses the
initialization proof and exact operation of a public protocol plan. Both
workers start. One calls, locks, executes and commits. The initial setup
and operation segments cover every ordinary instruction choice. The proof
extracts a scheduler path to the release, with the same observation,
physical store, replay ledger, debit and outstanding reservation.

[The links](../../tests/framework/protocol/ProtocolFrameLink.lean) retain an
arbitrary external assertion across the full update. Their positive and
negative judgments use the same post-operation heap, protected state,
worker values and release evidence.

| Link | First release | Permission omitted in the negative control |
|---|---|---|
| `cell` | Worker false increments 0 to 1, spending zero slots | Main's allocation permission for the protected integer |
| `fifo` | Worker true fails to pop, keeps 123 and spends one slot | Only the output allocation for worker true at block 11 |

`lostCell` and `lostOutput` refute reconstruction even with an Iris basic
update. The missing ticket stays outside the attempted update. Obtaining
the complete postcondition would duplicate that exclusive ticket in a
world allocated by the proof. The FIFO mutation retains the array and
peer allocations as well as both output values. `lostFifo` also rules out
dropping all three allocations. The argument requires an exclusive
resource. It does not apply to every assertion.

`cellReached` and `fifoReached` establish race-free prefixes up to the
first commitment. They make no final-outcome or fairness claim.
[The audit](../../tests/framework/protocol/ProtocolFrameAudit.lean) checks
the two links separately and excludes prior scheduler witnesses and fixed
execution from the new proofs.

## Reproduce

Work at the project root with the [protocol prerequisites](protocol.md)
already compiled. Set `protocol` to the absolute object directory containing
`ProtocolOpen.olean`, `ProtocolLink.olean` and
`tests/framework/{KernelDeps,AuditModules}.olean`. Set `out` to a new
absolute directory. Use Bash and the project toolchain.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
mkdir "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH):$protocol"
src=tests/framework/protocol
modules=(ProtocolFrame ProtocolFrameLink ProtocolFrameAudit)
for m in "${modules[@]}"
do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${modules[@]}"
```

The first two modules were silent. The audit emitted 14 named reports
using only `propext`, `Classical.choice` and `Quot.sound`. All three named
modules replayed.
