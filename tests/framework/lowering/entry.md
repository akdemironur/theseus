# Starting at a function invocation

The [scalar certificate](README.md) now has an optional first step
for the two functions in [loops.hpp](loops.hpp). Its input is a
single evaluated argument, a call site and a runtime store. Both
headers define functions without a calling expression. Evaluation in
the caller stays outside this result.

## One additional source action

[EntryStart](EntryStart.lean) accepts a signed value for `for_sum`
and an address for `for_find`. The typed function determines which
constructor is legal. The former adds one owned automatic block and
initializes an integer cell unless the allocation table is full.
The latter checks the addressed element and adds a non-owning name to
a fresh scope. It neither copies the object nor reads its field.
Errors keep the call site. `FromCall` includes the pending point at
cost zero. Every later prefix spends one step on binding, then follows
the existing source semantics. `progress` extends each live prefix for
either operand order. `failed` proves the only possible length and
endpoint after a failed binding.

The parameter action shares the abstract store and element check.
Its allocation calculation is independent. The later loop actions
share the usual local storage operations. A legitimate C++ reference
still needs a suitable live object and valid member storage. The
element check alone establishes neither the class nor the field value.
The concrete reference witness contains a live `SearchKey` and its
initialized member. A value intended to represent a C++ `int` must
likewise be representable. The model comparison also covers erroneous
stores without licensing such native calls.

## Transfer and uses

[EntryProof](EntryProof.lean) proves that both scope constructions
agree with `bindParam`, then derives the singleton gather and function
entry and uses `Step.invoke`. `Entry.simulate` matches every prefix
under policy `.all` with exactly as many imported steps and an empty
event word. The target starts at the direct call with only the
argument on the stack and no caller continuation. It requires runtime
mode and no pending class destructors. The target image retains the
full stack, pending code, memory or terminal outcome. `Entry.safe`
and `Entry.partialPost` transfer universal safety and conditional
postconditions to the typed machine in one direction. The [all-orders extension](orders.md) adds the reverse
implication for scalar comparisons and a termination proof for five
concrete inputs.

[Checked dispatch](EntryChecked.lean) uses the selected body from the
two binding readers. [Direct dispatch](EntryDirect.lean) uses the
selected definitions by reduction. Both derive the same statements.
[Concrete paths](EntryCases.lean) concatenate the typed segments from
[reached exits](exits.md), including the continue, retest and early
return. Each concrete path below is a witness for the listed choices.

| Argument | Order | Continue | Retest | Return | Normal result |
|---|---|---:|---:|---:|---:|
| `for_sum(2)` | left first | 85 | 98 | 140 | 2 after 160 |
| `for_find(key)` with `key.value == 2` | right first | 75 | 88 | 124 | 2 after 144 |

The last reference scope disappears while the original object and
member survive. The sum parameters and locals all expire.
A reference to a record with an uninitialized member binds successfully
and faults on the field read at step 38 in the right-first path.
The other order reaches that fault at step 41. The null and one-past
addresses fail on step one. The value form reports the modeled limit
on step one when the block table is full. The fault cases are model
proofs only.

[Controls](EntryControls.lean) prove uniqueness of this dispatch step,
exclude a hidden null fault, the wrong actual kinds, a copied reference
and an unallocated value parameter. [Audit](EntryAudit.lean) checks
the six imported modules, forbids target definitions in the reference
semantics, checks each route separately, compares both pairs of
endpoints and rejects the crossed pair. Both successful paths require
the actual exit laws. The old terminal proofs and scalar snapshots
are excluded.

## Focused reproduction

Start at the repository root with `LEAN_PATH` and `out` set by
[the exit check](exits.md#focused-reproduction) in the same shell.
Use its existing prerequisite objects.

```bash
set -euo pipefail
d=tests/framework/lowering
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
modules=()
for m in EntryStart EntryProof EntryChecked EntryDirect EntryCases EntryControls EntryAudit; do
  lean -j1 -DElab.async=false -R . -o "$out/$d/$m.olean" "$d/$m.lean"
  modules+=("tests.framework.lowering.$m")
done
leanchecker -v "${modules[@]}" > "$out/entry.log"
printf 'replaying %s\n' "${modules[@]}" | LC_ALL=C sort > "$out/entry.expected"
LC_ALL=C sort "$out/entry.log" | cmp - "$out/entry.expected"
```

Expect two matched pairs and seven named acknowledgements.
A development measurement used 23,527 source bytes and 5.55 seconds
for the seven elaborations, including both arms and the checks, and
8.04 seconds for named replay against the existing imports.
The accepted dependencies use at most `propext`, `Classical.choice`
and `Quot.sound`. The projection from Clang remains trusted.
