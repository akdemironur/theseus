# Replacement through the public UniqueInt contract

The [second client](../../examples/library/unique_b.cpp) transfers a new
allocation into a live owner, moves the owner into itself, and releases
and readopts the asset. A different allocation is acquired and reset
before the client throws the surviving integer. The handler returns 20.

[ReplacementMain.client](../../tests/framework/recovery/ReplacementMain.lean)
takes the public `Spec p V`, the original `Caller.EntryB` and three
representability proofs. The theorem works for arbitrary such integers.
[ReplacementLink](../../tests/framework/recovery/ReplacementLink.lean)
supplies the existing native translation, the linked implementation and
the actual inputs 10, 20 and 22. Every completed all-choice walk returns
20 with precisely the destructor entries for c, b and a at blocks 24, 4
and 1, offset and generation zero. The proof also gives the original
`VerifiedMain` judgment and an open return continuation in which all
42 slots, including the sentinel, are in-bounds tombstones.

## What the client checks

[Span](../../tests/framework/recovery/ReplacementSpan.lean) composes
ordinary statements at their actual continuations and retains an arbitrary
spatial frame. [The client](../../tests/framework/recovery/ReplacementClient.lean)
uses the registered public command and expression rules. Each inspection
reads physical values by agreement with the live ownership assertion.
Coverage and an in-bounds proof distinguish released slots from addresses
that were never allocated.

| Last source line | Slot count | Checked state |
|---|---:|---|
| 9 | 18 | a holds 10 at block 5 and b holds 20 at block 15 |
| 10 | 23 | Block 5 is gone, b is empty and a holds 20 at 15 |
| 13 | 31 | After self-move and readoption c holds 20 at 15, a and b are empty |
| 14 | 34 | c retains 20 while b owns 22 at 31 |
| 15 | 36 | Blocks 5 and 31 are gone, 15 still reads 20, all three destructors are pending |

The final getter spends one slot. [ReplacementExit](../../tests/framework/recovery/ReplacementExit.lean)
accounts for the exception object, three destructor receivers and the
copied handler parameter. The public destructor rule preserves the
exception and supplies the ordered entry word. The catch retires the
exception before returning. The report keeps earlier observations as
existential memory facts. It confers no permission to reuse earlier
resources. Only the destructor entries are projected by `RollbackTrace`.
The slot counts are assertions at live continuations.

[The controls](../../tests/framework/recovery/ReplacementControls.lean)
use the independent `witnessB` for reachability. A correct return value
with reordered, missing or stale-generation entries contradicts this
walk. Removing the handler breaks the public entry equation. Dropping
the moved allocation contradicts ledger coverage, and duplicating it
contradicts permission exclusivity. The resolver also rejects both
mutated output ledgers at the assignment. The stale load through block 5
gives the lifetime error.

[The dependency audit](../../tests/framework/recovery/ReplacementAudit.lean)
checks the open client without the implementation, old clients or
execution witness. It requires the actual operation, destructor and
catch laws, checks every linked route for the entry and implementation
proofs, and separates the witness. This is a new proof of the existing B
source. It covers successful acquisition followed by an explicit throw.
Allocation failure and same-address placement renewal remain separate.

## Focused reproduction

Use the project Lean toolchain and installed project objects for
`Theseus.Applications.OwnerRegistration`, `OwnerInput`, `Owner`,
`Theseus.Library.Unique.ClientEntry` and `Witness`. Set `support` to the
absolute directory containing `tests/framework/{KernelDeps,AuditModules}.olean`
and `out` to a new absolute path. From the repository root in Bash run

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH):$support"
src=tests/framework/recovery
mods=(Replacement{Exit,Span,Client,Main,Link,Controls,Audit})
for m in "${mods[@]}"; do
  lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

The focused check produced 37 named reports with only `propext`,
`Classical.choice` and `Quot.sound`, a silent audit and seven replay
acknowledgements. The source meter in `scripts/framework_measure.py`
counts 2,813 tokens for Exit and Span, 2,813 for Client and Main,
452 for Link and 1,569 for Controls and Audit. That is 7,647 new tokens.
The statement partitions, ledger indices, physical checkpoints and
unwind proof are supplied by hand. Existing support is additional.
OwnerRegistration, OwnerObserve, OwnerUpdate, OwnerTransfer, OwnerDeclare,
OwnerLedger, Unique.Leave and Library.Catch contribute 11,961 tokens
when charged as whole files. That subtotal excludes the rest of the
import graph, native translations and C++.
