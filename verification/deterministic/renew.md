# Placement through an alias and recovery after failure

[The public caller](../../tests/framework/recovery/RenewClient.lean) takes
an entry proof, the initial world equation and a `Contract` for one
selected placement expression. For every ghost name and suspended
continuation the contract exchanges the generation 0 cell for generation
1 at the same address. The caller frames both storage owners and a second
live integer. It obtains both reads from the indexed permissions, proves
both operand orders of the addition and retires all four permissions.
`Result` gives an arbitrary continuation the publication facts and the
heap with three in-bounds tombstones, including the sentinel, at the
return jump.

[The native link](../../tests/framework/recovery/RenewLink.lean) selects
statement 3 of `main` in [renew.cpp](../../tests/framework/renew.cpp).
The reference d2 designates d0 and owns no slot of its own. The direct
provider uses `Renewal.renew`. The composed provider proves the outside
frame and scalar update for `LifetimeComposition.renewal`, then supplies
the separate indexed update to `Fragment.indexed`. Both prove the same
`Contract site` and feed the same client. The initializer stores 41 over
41. The reserved slot remains addressable but unreadable, and the old
cell permission contradicts the new heap even though the two loads
agree. The kept value is 7. Every completed all-choice walk returns 48
with an empty destructor entry word. An independent execution witness
establishes reachability.

## A failing initializer

[RenewFailure](../../tests/framework/recovery/RenewFailure.lean) uses the
existing public Lean program `Examples.placementRetry` separately from
the native translation. It saves 7, increments n and throws 34 during
initialization. [RenewCancel](../../tests/framework/recovery/RenewCancel.lean)
requires the actual unwind scan to select the matching abort action
and suffix. This accounts for the skipped operands before the pending
commit. The original exception, residual stack and outside blocks
survive. The indexed rule turns the generation 1 reservation into an
ended slot, retaining the storage.

[RenewRecover](../../tests/framework/recovery/RenewRecover.lean) issues
the indexed permissions at the throw cut after proving the all-choice
prefix. It frames the original owner, saved value, counter and exception
across cancellation. Catching by value adds a separate owner and cell.
The retry computes 7 + 34 + 1 in all permitted operand orders and
publishes generation 2. The checked release path leaves six tombstones
at the return jump, and the indexed update consumes all ten permissions.
The exact outcome is normal 42. Reachability here follows separately by
progress of the path through retry.

[RenewControls](../../tests/framework/recovery/RenewControls.lean)
rules out restoring the former value or undoing the increment. In the
alternative handler the actual read through the retained address reaches
a lifetime fault and excludes every `VerifiedMain`. A nonempty destructor
entry word contradicts the retry path. [RenewAudit](../../tests/framework/recovery/RenewAudit.lean)
checks the dependencies of each route, forbids the existing example
outcome proofs, keeps the witness out of the client and checks each
imported proof occurrence. Eight equations for `Logic.resume` occur in
both RenewCancel and RenewClient. The audit checks their signatures and
traverses both proof bodies.

## Focused reproduction

Use the project toolchain, existing project objects and native importer.
Set `support` to an absolute directory containing
`tests/framework/{KernelDeps,AuditModules,AuditParts}.olean` and `out` to
a new absolute directory. Run from the repository root in Bash.

```bash
set -eu
mkdir "$out"
mkdir "$out/input" "$out/objects"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out/objects:$(lake env printenv LEAN_PATH):$support"
input="$out/input/RenewProgram.lean"
cmd=(.lake/build/bin/theseus import tests/framework/renew.cpp "$input"
     --name Theseus.Tests.Renew.program)
"${cmd[@]}" --write
"${cmd[@]}"
lean -j1 -R "$out/input" -o "$out/objects/RenewProgram.olean" "$input"
src=tests/framework/recovery
mods=(Renew{Client,Link,Cancel,Failure,Recover,Controls,Audit})
for m in "${mods[@]}"; do
  lean -j1 -R "$src" -o "$out/objects/$m.olean" "$src/$m.lean"
done
leanchecker -v RenewProgram "${mods[@]}"
```

The focused check reported 45 named proofs with only `propext`,
`Classical.choice` and `Quot.sound` and eight replay acknowledgements.
The source meter in `scripts/framework_measure.py` counts 2,985 tokens
for Client and Link, 4,014 for Cancel, Failure and Recover, and 1,828
for Controls and Audit. The 8,827 authored tokens exclude 664 generated
tokens, C++ and existing support. Renewal, LifetimeComposition,
IndexedLifetime, GuardRules and Library.Catch together contribute 14,944
tokens as whole files. That subtotal excludes the rest of the graph
and the example program in Examples. The statement partitions, memory
layouts, slot lists and continuation shapes are manual. These checks
cover scalar replacement at the stated sites and make no claim about
arbitrary record replacement or generic generation of recovery plans.
