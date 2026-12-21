# Spatial matching in two guarded clients

The [match and wand cases](matrix/plan.json) use the unchanged
[spatial planner](spatial.md) at a public method call. The two clients
share neither a provider nor an inventory. Each takes only its library
specification and proves `Automatic.Complete` for the imported program,
including cleanup at the early return.

| Client | Guard execution | Result | Allocation witness |
| --- | --- | --- | --- |
| [Move](../../tests/framework/guarded_move.cpp) | The moved-from receiver returns null twice. The first test skips the other get and the second calls it. | 27 | Acquire and release the same allocation |
| [Pop](../../tests/framework/guarded_pop.cpp) | The two empty tests both return false. The first branch skips pop. The second pops from the first list and skips the final pop. | 39 | Acquire two distinct nodes and release them in acquisition order |

[GuardMove](../../tests/framework/planner/GuardMove.lean) lends the
receiver handle to `Get`. A restoring implication holds the original
asset while the sibling inventory stays in the frame. The observation
returns the same pointer, spends one slot and emits no event.

[GuardPop](../../tests/framework/planner/GuardPop.lean) uses the checked
lexical permutations to focus the list and output. The inner loan keeps
the output allocation ticket. The outer loan retains the other bindings,
including the second list. The call consumes the list permission and
the old signed cell. Its post supplies the tail and a cell containing
the head value on success or the old value on failure. Two applications
of `Take.restore` rebuild the owned output and then the inventory.
`Frame.update` uses the actual pop effect and disjointness. A hit costs
two slots, a miss costs one, and a skipped right operand costs zero.

## Four proofs of the same client

Use `GuardMove` or `GuardPop` as the namespace. The public proof
`routed` uses `cpp_client` with local operation registrations and
requires exactly the extraction and return laws in `Route`. Its
method adapter lifts those laws through `Take.rule` with the caller's
continuation and history. The exposure lemmas, receiver resolution,
frame proofs and two method adapters are handwritten.

| Spatial proof | Open theorem | Linked theorem | Attempt counts for extraction and restoration |
| --- | --- | --- | --- |
| Iris by hand | `manual` | `manualLink` | No planner |
| `cpp_spatial` | `scan` | `scanLink` | No planner counter |
| `cpp_ordered` | `ordered` | `orderedLink` | Move 2 and 3, pop 5 and 5 |
| `cpp_reserve` | `client` | `complete` | Move 2 and 3, pop 5 and 5 |

The [alternatives](../../tests/framework/planner/GuardAlternatives.lean)
change only the two spatial premises. The counts are per tactic call
on symbolic goals with a limit of 256. Neither guarded case needs
backtracking to succeed. There is no timing or efficiency conclusion.

[GuardLink](../../tests/framework/planner/GuardLink.lean) installs the
implementations. All eight links prove `Complete`. The bounded links
also expose `verified` at `VerifiedMain`. The [independent witnesses](../../tests/framework/planner/GuardWitness.lean)
use fuel 1200 and 2000 respectively for reachability and one allocation
trace per program. The [results](../../tests/framework/planner/GuardResults.lean)
characterize the exact outcome sets and refute 3 and 76. The inventory
orders are existential observations.

[Controls](../../tests/framework/planner/GuardControls.lean) exclude a
charged skip, repeated ownership, either missing return token and a
second return. The pop effect on a nonempty list contradicts both the
old live list and any attempt to supply a freed payload to a wand.
[GuardAudit](../../tests/framework/planner/GuardAudit.lean) compares
the open and linked theorem types across routes, checks dependencies
per root and inspects complete module payloads. The open proofs exclude
the implementation and witness modules. The displaced get and pop
adapters remain available through imports but are excluded from the
proof dependencies. The audit counts direct references in the proof
terms, including both restorations and the actual short-circuit arms.

## Focused reproduction

Start at the project root with the pinned dependencies, installed
importer and compiled project modules. Set `support` to the absolute
directory containing the compiled `tests.framework.KernelDeps`,
`tests.framework.AuditModules` and `tests.framework.AuditParts`.
Use a new external directory for `work`. Keep both source labels
`case.cpp` and the header paths relative to the fixture directory.

```sh
set -eu
root=$PWD
export LEAN_NUM_THREADS=1
obj="$work/objects"
mkdir -p "$obj"
export LEAN_PATH="$obj:$(lake env printenv LEAN_PATH):$support"
make_guard_import() {
  dir="$work/$1"
  header="examples/library/$2.hpp"
  mkdir -p "$dir/examples/library"
  cp "tests/framework/guarded_$1.cpp" "$dir/case.cpp"
  cp "$header" "$dir/$header"
  for entry in .lake lean-toolchain lake-manifest.json lakefile.toml
  do
    ln -s "$root/$entry" "$dir/$entry"
  done
  (
    cd "$dir"
    importer="$root/.lake/build/bin/theseus"
    "$importer" import case.cpp "$3.lean" --name "$4" --link "$header" --declarations --write
    "$importer" import case.cpp "$3.lean" --name "$4" --link "$header" --declarations
  )
  lean -j1 -DElab.async=false -R "$dir" -o "$obj/$3.olean" "$dir/$3.lean"
}
make_guard_import move unique_int Program Campaign.program
make_guard_import pop int_list GuardPopInput GuardPop.program
src=tests/framework/planner
set -- GuardMove GuardPop GuardAlternatives GuardLink GuardWitness GuardControls GuardResults GuardAudit
for mod in "$@"
do
  lean -j1 -DElab.async=false -R "$src" -o "$obj/$mod.olean" "$src/$mod.lean"
done
leanchecker -v GuardPopInput "$@"
```

The development check reused the existing [move input](join.md)
after comparing its staged sources. The pop input passed native write
and readback. Named replay covered the pop input and eight new modules
against installed imports. It leaves the imported environment and the
move input outside this replay.
