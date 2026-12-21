# Checked slot arithmetic for list reversal

The [selected method](../../../examples/library/int_list.hpp#L27) reserves
a slot for `prev` and a new slot for `node` on each iteration. Leaving
the block retires that slot but keeps its position in the store.
[LinkedReverse](LinkedReverse.lean) starts with the linked definition and
the existing `IntList.reverse_step`. It supplies that step's strict room
premise and establishes the next iteration's budget, including all
retired slots. This is a storage limit in the execution model. No C++
integer addition is inferred from it.

[LinkedRoom.debit](LinkedRoom.lean) assumes `x + y ≤ 2^31` and `z + 1 ≤ y`.
Here `x` counts occupied positions, `y` counts reserved positions and `z`
counts the remaining need. At entry `x` includes the receiver and `z`
is the entire list length. At a loop step `x` includes the receiver,
`prev` and all previous holes, and `z` is the tail length. Two literal
`Pure.Linear` traces prove `x + 1 + z ≤ 2^31` and `x < 2^31` at costs 3
and 5. The second adds nonnegativity of the tail length to the first.
The Lean bridges check each natural cast and the strict endpoint.

[LinkedClient](LinkedClient.lean) installs that reversal through the
existing ownership exchange. It closes the public invocation for every
linked program and the [two-list client](../../../examples/library/list.cpp)
with result 42 and no exceptional result. The method also retains the
no-allocation trace theorem. The direct arithmetic control uses `omega`.
[LinkedAudit](LinkedAudit.lean) checks ten pairs of theorem types, including
the library and application paths, and checks required and forbidden
proof dependencies through opaque bodies. The client imports the prior
providers for other methods. Its proof cannot use their completed
reversals, aggregate implementations or prior client result.

[Controls](LinkedControls.lean) reject an unpaid declaration, bad reference,
omission, unrelated row, exchanged target and one extra slot. The numeric
countermodels concern the slot inequalities alone. The downstream producer
recovers both literal traces and declines the stronger target. This exercise
counts one reversal and its client. It changes no defaults and establishes
no speed advantage.

## Focused reproduction

From the project root use existing project imports and the already compiled
`tests.framework.KernelDeps` and `tests.framework.AuditModules` in
`$support/tests/framework`. Set `$out` to an empty external directory.

```sh
set -eu
d=tests/framework/pure
mkdir -p "$out/$d"
cp "$support/tests/framework/KernelDeps.olean" "$support/tests/framework/AuditModules.olean" "$out/tests/framework/"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)" LEAN_NUM_THREADS=1
set --
for name in LinkedRoom LinkedReverse LinkedClient LinkedControls LinkedAudit
do
  lean -j1 -R . -o "$out/$d/$name.olean" "$d/$name.lean"
  set -- "$@" "tests.framework.pure.$name"
done
leanchecker -v "$@"
```
