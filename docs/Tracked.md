# Tracked element moves

The [element declaration](../examples/library/mini_vector.hpp#L22-L42)
has an explicit nonthrowing rvalue constructor and assignment operator.
The [linked syntax](../Theseus/Library/Mini/TrackedSyntax.lean) separates
those overloads from direct construction and the fallible copy constructor.
The live element owns a root, two members, and the value of each member.
Its associated plan outlives it. A move leaves the plan's resources framed.

Import `Theseus.Library.Mini.TrackedMoveAPI` to use the public
[assignment and constructor contracts](../Theseus/Library/Mini/TrackedMoveAPI.lean).
Both are parameterized by the program and the element view. The namespace
below is `Theseus.Library.Mini.Tracked`.

* `Transfer.Assignment.assign` returns a reference to the destination
  and restores exclusive ownership of both elements. The destination gets
  the source's old integer and the source becomes zero. Their plans need
  not coincide. The identities and the stored plan pointers stay put.
  `Transfer.Assignment.self` has a single resource, preserves its integer
  and returns the same reference. Each path retires one private receiver.
* `Transfer.Constructor` applies to the new-expression in a temporary
  scope. The xvalue expression must designate the owned source without
  changing memory. The fresh destination takes the old integer and plan
  pointer. The source remains live with integer zero. On this path the
  machine needs four indices for the new record, two members and receiver.
  Construction by direct value or a charged copy needs five.
* The physical rules assume ordinary continuation handling for assignment,
  the specified live objects, enough append-only indices and the model's
  successful underlying allocation. No copy budget or allocation hook is
  charged by these two element moves. The explicit allocation hook in
  `reserve_move` runs separately before placeholder creation.

[Transfer.assignment](../Theseus/Library/Mini/TrackedTransfer.lean)
uses [Transfer.assign and Transfer.self](../Theseus/Library/Mini/TrackedAssign.lean)
to check the pointer comparison and return through the real call frame.
[Transfer.constructor](../Theseus/Library/Mini/TrackedMoveRules.lean)
uses [Build.new_move](../Theseus/Library/Mini/TrackedMoveConstruct.lean)
to initialize both fields before resetting the source. `Transfer.issue`
uses the old ticket coverage and precise write footprint to issue the
resulting pair. The two roots cannot be confused with one another.
[The regression](../tests/MiniTrackedMoves.lean) checks both contracts,
the reference result and the impossibility of reusing the source identity.
The [reserve_move syntax](../Theseus/Library/Mini/RelocateSyntax.lean)
checks both loops and the selected assignment at their imported positions.

```sh
lake build Theseus.Library.Mini.TrackedMoveRules Theseus.Library.Mini.TrackedCreator Theseus.Library.Mini.Links Theseus.Library.Mini.RelocateSyntax
lake env lean tests/MiniTrackedMoves.lean
python3 tests/mini_import.py
```

For independent native, value, identity, destruction and allocation
checks use the [tracked move draws](../fuzz/README.md#moving-tracked-elements).
The [D71 entry](../DISAGREEMENTS.md#d71--assigning-through-named-object-pointers)
records the initial admission limit for assignments through pointers.
