# Structural descriptions and checked operation adapters

[Structural](../../Theseus/Framework/Structural.lean) interprets one
typed model description as physical support, a layout predicate and
a spatial assertion. A block leaf supplies its layout test and BI
permissions. The interpreter derives support membership, bounds,
frame preservation, product splitting, exposure with a restoring wand,
and absence of duplicate physical blocks in a valid product. A product
owns disjoint blocks. Keep the allocation and all element tickets of
one block in one leaf. A successful layout check never grants a ticket.
`Description.table` also requires explicit names, root, destructor,
cost, root coverage and active phase to construct an automatic ledger.

The [view fixtures](../../tests/framework/views) use three different
ownership conventions.

| Source | Derived facts | Supplied laws and boundaries |
| --- | --- | --- |
| QueueDescription | Record and borrow support, frame, equality of resources and clients returning 0 and 20 | The caller retains allocation ownership. Wrapped uses the queue's concrete circular order, proves a one-turn split and focuses a single cell. Certified methods are reused. |
| Unique | Optional dynamic pointee, generated registration, bundle, cleanup, move, self-move and clients returning 42 and 20 | The method provider supplies actual effects. An empty handle still has a receiver. Its scope cleanup remains due. |
| ChainDescription and ChainLink | Recursive materialization, separated layout, compatibility at a cut, generated frame and linked client returning 42 | The node laws fix the payload and link, the endpoint and the identity convention. Reversal uses the existing execution path and a new spatial induction in Chain. Other operations are selected individually. |

Splitting a segment requires endpoint exclusion. The two equal payloads
in the chain example have distinct roots. The examples reject a cycle,
a shared child, an incorrect circular order, a second owner, an invalid
self-transfer as a distinct transfer and a live block outside the cover.
The `ChainView.client` control uses a bundled dispatcher for other cases.
`ChainDescription.client` excludes that dispatcher's transitive closure.

[Intervals](../../Theseus/Framework/Intervals.lean) distinguishes an
initialized prefix from its uninitialized tail. `Prefix.fill` issues a
validated batch, writes 11 and 13 after 7 at generation 4, and returns
two adjacent slices with a single owner. It retains the independent
owner of a zero-length allocation. The memory fixture checks stale
generation, phase, extent and permission failures. Its initial heap
has no source reachability claim.

[Refinement](../../Theseus/Framework/Refinement.lean) adds checked
output facts to a supplied indexed rule. Functional synthesis requires
a proved choice and uniqueness. A relational escape keeps possible
outputs explicit. A loan exposes a part and a linear obligation to close
it with the updated value. RefineQueue checks pop and cleanup.
[The same-allocation caller](../../tests/framework/views/endpoint/README.md) keeps an output and a trailing cell outside the borrow.
RefineUnique checks observation, assignment, self-assignment and
write-back. These are adaptations of existing provider rules. No
inference of a method body from its postcondition is assumed.

## Focused reproduction

Use the pinned environment with the existing Queue, Unique and
IntList project dependencies available. Set `d` to an unused absolute
directory. The import order below also separates the fixture names
from the framework modules.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir -p "$d/tests/framework" .lake/build/lib/lean/Theseus/Framework
fw=Theseus/Framework
for m in Structural Intervals Wrapped Segments RecursiveView Refinement
do
  lake env lean -j1 -R . -o ".lake/build/lib/lean/$fw/$m.olean" "$fw/$m.lean"
done
lake env lean -j1 -R . -o "$d/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
src=tests/framework/views
export LEAN_PATH="$d"
set -- Queue QueueDescription Unique Chain ChainDescription ChainLink Prefix \
  RefineQueue RefineUnique ViewsAudit
for m in "$@"
do
  lake env lean -j1 -R "$src" -o "$d/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.Structural Theseus.Framework.Intervals \
  Theseus.Framework.Wrapped Theseus.Framework.Segments Theseus.Framework.RecursiveView \
  Theseus.Framework.Refinement "$@"
```

[ViewsAudit](../../tests/framework/views/ViewsAudit.lean) checks 14
transitive dependency conditions. The focused development checks
validated 99 named axiom reports. The one-thread module checker
acknowledged 16 modules in 15.38 s. After fully qualifying the excluded
queue namespace, the changed audit module alone took 0.97 s.
This is an observation on the
development objects. It provides no paired cost comparison.
