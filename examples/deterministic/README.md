# Public composition cases

These sources implement the public selectors in the
[execution matrix](../../verification/deterministic/matrix/plan.json).
They are development inputs. The native importer checked five headers
and eight linked clients, each with a separate readback. Focused Lean
checks established the eight aggregate header prefixes and the positions
below. Independent public proofs, transport and transfer remain separate.

## Intended observations

Accumulator starts at a supplied integer between 0 and 10 inclusive.
An accepted advance adds one and returns true. At 10 it returns false
and preserves 10. The alternative stores the initial value and the number
of accepted advances in two fields. Both are nonnegative and their sum
is at most 10. Keep one client contract for either representation.

OwnerCell owns either nothing or an initialized, separately allocated int.
Its observer lends the address. Transfer requires no new allocation. It
refuses self-transfer, an occupied destination or an empty source. On
success the same allocation moves to the destination, and both handles
still require destruction. Reset to null puts the old asset under a local
owner and releases it at scope exit. A non-null replacement carries its
own fresh allocation permission. Dereferences in the callers require the
successful allocation and ownership facts. Allocation failure paths have
their own semantic obligations.

| Selector | Source | Expected normal result after successful allocations |
|---|---|---:|
| api-a | step.cpp | 4 |
| api-a | refuse.cpp | 10 |
| api-b | transfer.cpp | 12 |
| api-b | recover.cpp | 18 |
| combined | combined.cpp in both orders | 7 |

Both orders use the same main. First advance A, then transfer B's asset
and destroy the two cells in reverse construction order. The receiver
owns the asset at destruction. Only then observe the still-live A.
The transport cases are A's advance in BA and B's destructor in AB.
Bind the source and target table positions and all field and local IDs
from each native import before building the map.

The count specialization takes distinct cursor and sentinel objects,
which can designate the same position. The live input is one initialized
range with a length bounded by the largest signed int. Count matches,
return the count, and advance the mutable cursor to the sentinel. The
instantiation function requests both pointer and object traversal for
each of signed and unsigned payloads. Its example data grant no proof
or coverage of the full range of inputs.

## Native import recipe

From the repository root with the pinned `theseus` binary already built,
use a separate output directory for every arm. Repeat each invocation
without `--write` to validate the fresh translation. For example, this
selects the AB include order.

```bash
set -eu
src=examples/deterministic
out=$(mktemp -d)
binary=.lake/build/bin/theseus
header="$src/ab/both.hpp"
roots=(--include "$src/ab" --include "$src" --include "$src/a" --include "$src/b")
for mode in write read
do
  flags=()
  if [ "$mode" = write ]; then flags=(--write); fi
  "$binary" import "$header" "$out/AB.lean" --name Pair.ab --library \
    --declarations "${roots[@]}" "${flags[@]}"
  "$binary" import "$src/combined.cpp" "$out/ClientAB.lean" --name Pair.clientAB \
    --link "$header" --declarations "${roots[@]}" "${flags[@]}"
done
```

For BA use `ba/both.hpp`, replace the first root with `ba`, and use
distinct module and declaration names. For A alone use
`accumulation.hpp` with roots `$src` and `$src/a`. To select its
substitute, replace only the second root with `$src/alternative`.
For B alone use `b/owner.hpp` with the single root `$src/b`.
The public proofs still require separate clean imports and actual
`Header.Linked` witnesses.

## Native binding checks

The following positions are zero based. Record and function positions
refer to `Program.records` and `Program.funcs`. Each field has slot zero.
The first argument after `this` in the constructor is the first shifted
ID in each header.

| Source → target | Record | Function | Constructor argument | Field | Key | Compiler type |
|---|---|---|---|---|---|---|
| A → BA | 0 → 1 | 1 → 6 | `d0` → `d5` | `value` `d1` → `d6` | `_ZN11Accumulator7advanceEv` | `bool () noexcept` |
| B → AB | 0 → 3 | 1 → 15 | `d0` → `d32` | `ptr` `d1` → `d33` | `_ZN9OwnerCellD1Ev` | `void () noexcept` |

For each selected function the first member expression is at
`[0,0,0,0,0]` from its body under `Occurrence.Node.atPath`. In A this
reads the refusal guard at `a/accumulator.hpp:11:9`. In B it supplies the
operand of `delete` at `b/owner.hpp:11:34`. The two deleted declarations
`_ZN9OwnerCellC1ERKS_` and `_ZN9OwnerCellaSERKS_` occur in the source
labels and have no function definition in B, AB or BA.

Both combined imports place `main` at function position 19. Its
`advance`, `transfer_to` and final `get` calls have paths `[1,0,0]`,
`[2,2,0,0]` and `[3,0]`. The implicit cleanup between the last two
calls still requires a lifetime proof. Recheck each position against
the current import before using it in a proof.
