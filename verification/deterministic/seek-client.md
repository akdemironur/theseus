# Linking the first-match schema to public callers

[SeekClientLink](../../tests/framework/algorithms/SeekClientLink.lean)
applies [SeekSchema.contract](../../tests/framework/algorithms/SeekInstances.lean)
directly to the three [open callers](../../Theseus/Applications/SeekClient/Public.lean).
It imports the selected programs and their public specification. The old
complete implementation, linked results and witnesses enter no safety proof.

| Native input | Selection | Link and result |
| --- | --- | --- |
| [Pointer](../../examples/library/search_pointer.cpp) | Signed integers, four cells | `linkPointer` gives 1, the first 7 in the window starting at 1. |
| [Cursor](../../examples/library/search_cursor.cpp) | Unsigned integers, two cells | `linkCursor` gives 2. The key occurs before the window. |
| [Guarded](../../tests/framework/search_guarded.cpp) | Unsigned integers, four cells | `guardedLink` checks the header directly. Both the cursor probe and the pointer fallback give 0. |

The [header](../../examples/library/search.hpp) requires an initialized range
with `first ≤ last ≤ N`. The public operation borrows the searched slice,
preserves the frame and requires room for the selected mode. The existing
caller discharges these obligations on its own initialized array. The result
is the first absolute match or the end index. The [selection input](../../examples/library/search_selection.cpp)
also instantiates signed length two. No fourth main is claimed.

## Focused reproduction

Use the pinned toolchain with project dependencies already installed,
including the public callers, library links, `Theseus.Logic.Normal`,
`Theseus.Applications.SeekWitness` and, for comparison only,
`Theseus.Applications.SeekResults`. Follow [the schema guide](algorithm.md)
first. Set `objects` to its absolute flat module directory containing
`SeekSchema`, `SeekRuns`, `SeekInstances` and the two audit helpers under
`tests/framework`. Choose an unused absolute external directory `d`.

```sh
set -eu
mkdir "$d"
export LEAN_NUM_THREADS=1 LEAN_PATH="$d:$objects"
src=tests/framework/algorithms
for m in SeekClientLink SeekClientAudit SeekClientCompare
do
  lake env lean -j1 -DElab.async=false -R "$src" -o "$d/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v SeekClientLink SeekClientAudit SeekClientCompare
```

[SeekClientAudit](../../tests/framework/algorithms/SeekClientAudit.lean)
checks the actual proof application, including the program, selection and
link. It excludes old providers, checks caller independence and requires
the schema and traversal dependencies. It combines the safety theorem
with the [independent witnesses](../../Theseus/Applications/SeekWitness.lean)
only for exact outcomes. Safety gives progress on reachable live states
and restricts final outcomes. The witnesses establish existence.

[SeekClientCompare](../../tests/framework/algorithms/SeekClientCompare.lean)
imports the old results afterward. It compares the provider signature and
three verified-main, three safety and three outcome types. It rejects the
pointer versus cursor comparison. Expect ten named axiom reports, ten
matching endpoint messages and three module acknowledgements on replay.
These are focused development checks using existing translations. A fresh
native rebuild and paired cost attribution are separate requirements.
