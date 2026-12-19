# UniqueInt machine rules

The declarations in [unique_int.hpp](../examples/library/unique_int.hpp)
are checked against [the imported syntax](../Theseus/Library/Unique/Syntax.lean).
Every execution theorem below takes a `Header.Linked library p` witness.
Theorems apply to linked programs with the same declarations and arbitrary
caller stacks, subject to their dispatch premises. They do not normalize
a complete client program.

## Representation

A site records the automatic root and a separately reserved pointer
member. The root is reserved before evaluating the argument. The member
comes after any allocation or temporary slots used by the argument, so
its block number need not be the root's successor. `Fresh.begin_arg` and
`Fresh.begin_empty` expose the exact continuation at this boundary.

`Ready m s q` records the live layout, the pointer cell and its physical
target. `none` means null. For `some j`, the member points to offset zero
of a single dynamically allocated integer. Spatial exclusivity comes
from the Iris permissions. A physical `Ready` fact alone confers no
authority to consume an allocation.

## Effects

The last column counts newly appended machine block slots. Retired slots
remain in the block map as holes. Constructor counts start after the
destination reservation and the argument evaluation.

| Machine theorem in `Theseus.Library.Unique` | Effect | Slots |
| --- | --- | ---: |
| `empty` | Registers an owner holding null | 2 |
| `adopt` | Registers an owner holding the supplied pointer | 3 |
| `move` | Calls the source's `release`, registers the destination and keeps the source alive with null | 4 |
| `get` | Returns the pointer, preserving all prior blocks | 1 |
| `release` | Returns the old pointer and stores null | 2 |
| `reset` | Deletes the old pointee if present and stores the replacement | 2 |
| `assign_self` | Skips both nested calls and returns the receiver by reference | 1 |
| `assign` | Releases the source, resets the destination and returns the receiver by reference | 5 |
| `destroy` | Retires the pointee if present, the pointer member and the root | 1 |

The rules require room below the machine's block limit. The distinct
assignment rule requires separate roots and disjoint non-null targets.
Retaining a valid replacement after reset similarly requires the new
allocation to differ from the old one. The move constructor takes a source
whose member predates reservation. `Object.Ordinary` excludes pending
caller instructions that override receiver dispatch. During initialization,
the proof checks that the destination's pending registration does not
override the nested call on the source.

Destructor execution records one `entered` event with the root address,
generation zero and the destructor name. Construction, assignment and
ordinary methods have empty rollback traces. Allocation events inspected
by the CLI form a separate projection.

## Focused checks

Run from the checkout root.

```sh
lake build theseus Theseus.Library.Unique.MoveConstructor \
  Theseus.Library.Unique.Assignment Theseus.Library.Unique.Destruction
lake env lean tests/UniqueConstructor.lean
lake env lean tests/UniqueDestruction.lean
python3 tests/unique.py
EPHYRA_REGRESSIONS_DIR="$(mktemp -d)" EPHYRA_SEED=20270109 EPHYRA_TESTS=10 \
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential \
  unique_transfers -- --exact --nocapture
```

The constructor regression checks the full empty declaration and a
`get` after moving. The destruction regression checks both disposal and
preservation of a previously transferred target. The CLI check compares
outcomes and allocation identity and order, then pairs deleted copy
operations with valid moves in the same import environment.
