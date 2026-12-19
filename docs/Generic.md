# Proving selected C++ template instantiations

The kernel proves the behavior of selected deep embeddings. Clang
checks well-formedness, performs lookup and deduction, selects overloads
and instantiates their bodies. The [linked importer](HeaderImport.md)
retains the selected identities, field order, parameter IDs, types,
value categories, source positions and executable expressions. The
proof boundary includes the native translation and the configured
x86-64 target. None of these theorems quantify over unselected C++
instantiations or prove the compiler correct.

| Header | Selections | Correspondence in Lean |
| --- | --- | --- |
| [Reference array](../examples/library/ref_array.hpp) | `int`, `Tracked` × signed capacity 2, 4 | [RefArray.selected](../Theseus/Library/RefArray/Translation.lean) |
| [Subrange search](../examples/library/search.hpp) | `int`, `unsigned` × unsigned capacity 2, 4 × raw, object | [Search.selected](../Theseus/Library/Search/Translation.lean) |

Both `selected` theorems compare the imported records and complete
function bodies against a common syntax parameterized by types,
capacities, names and local IDs. `Matches.link` transports their
lookups to each caller. `Selection.distinct` separates the mangled
function identities. `reject_mixed_names` rules out a dictionary from
a different selection even when source locations coincide.

## Reference arrays

[ref_array_instances.hpp](../examples/library/ref_array_instances.hpp)
selects the four instances in an unused inline function. Including the
same header in every caller also preserves the IDs of the unchanged
[MiniVector header](../examples/library/mini_vector.hpp). `Tracked`
objects use its actual constructor, plan and nontrivial destructor.

The [public contract](../Theseus/Library/RefArray/Contract.lean)
separates the array of pointer slots from its referents. A client loans
the initialized slots exclusively. `Handles` requires live pointees
outside the writable storage. Two handles may designate the same
object. The proof allows repeated identities without duplicating any
permission to write or dispose of a pointee. All indices must be in
range, the capacity must be at least two and below 2³¹, and the caller
must supply space for the method's private blocks.

| Operation | Rule on a sequence of handles | Private blocks |
| --- | --- | --- |
| `size()` | Return the length | 1 |
| `slot(i)` | Return the address of slot `i` | 2 |
| `at(i)` | Return a const reference to the designated object | 2 |
| `exchange_ends(a)` | Exchange the two endpoint handles and preserve the middle | 9 |

[RefArray.generic](../Theseus/Library/RefArray/Implementation.lean)
takes an element model, a representation, an operations dictionary and
a match for the free function. The model supplies projection and
preservation lemmas for [integers](../Theseus/Library/RefArray/ScalarModel.lean)
or [tracked objects](../Theseus/Library/RefArray/Elements.lean).
The representation uses the indexed region and its two-cell exchange
rule. The [algorithm](../Theseus/Library/RefArray/Algorithm.lean)
executes the temporary declaration and four nested `slot` calls.
[Trace.run](../Theseus/Library/RefArray/Trace.lean) composes the public
rules over a finite lawful history with a cumulative space bound.
`History.permutation` preserves the multiset of identities and
`History.involution` restores the initial order after any even number
of consecutive exchanges.

[Caller.verify](../Theseus/Library/RefArray/Client.lean) takes abstract
setup and operation contracts plus verified local lifetimes. Its
integer and tracked applications share the exchange and read proof.
The tracked [exit proof](../Theseus/Library/RefArray/ObjectLifetime.lean)
records destruction of the two distinct objects in reverse order and
proves that no live block remains after the plan leaves scope.
[Results](../Theseus/Library/RefArray/Results.lean) gives exact normal
outcomes 42 for [ref_a.cpp](../examples/library/ref_a.cpp) and 20 for
[ref_b.cpp](../examples/library/ref_b.cpp). The controls exclude the
original first value in both cases.

## Positions and first match

The search uses a [separate selection unit](../examples/library/search_selection.cpp).
[Iter.Owner](../Theseus/Logic/Iterator.lean) includes block, generation,
element type and extent. A span requires equal owners, ordered positions
and a live upper endpoint. The one-past position is comparable but
cannot be read. [Iter.borrow](../Theseus/Logic/IteratorRules.lean)
provides a separate permission for the cells. It splits and rejoins at
an arbitrary index. A cell update preserving block shape and lifetime
preserves positions. It does not imply unchanged values. Ending the
lifetime, replacing the generation or retiring the allocation invalidates
old positions. [Search.reallocate](../Theseus/Library/Search/Lifetime.lean)
uses actual array allocation and deletion transitions to separate an
old end from the new end and invalidate every old index.

The [contract](../Theseus/Library/Search/Contract.lean) borrows exactly
`[first,last)` in a live scalar array with `first ≤ last ≤ N`. It
returns `first + seek key xs`, where `xs` is the borrowed list. The
[first-match theorem](../Theseus/Library/Search/Model.lean) proves that
no earlier item matches, the selected item matches when in bounds, and
the result equals `last` exactly on a miss. This covers repeated values
and an empty interval. `Spec.framed` preserves the untouched prefix and
suffix while recovering every borrowed cell.

The [traversal proof](../Theseus/Library/Search/Traversal.lean) uses the
remaining list as its induction argument. Both [raw pointers](../Theseus/Library/Search/Raw.lean)
and [class iterators](../Theseus/Library/Search/Objects.lean) instantiate
that traversal. The class path executes aggregate initialization, equality,
inequality, const dereference and prefix increment. It checks the end
before reading, advances only after a mismatch and retires each local.
[Cost](../Theseus/Library/Search/Cost.lean) bounds private blocks without
requiring a known answer. [Caller.verify](../Theseus/Library/Search/Client.lean)
uses the public contract. [Results](../Theseus/Library/Search/Results.lean)
proves that [the pointer caller](../examples/library/search_pointer.cpp)
returns 1 on duplicates and [the cursor caller](../examples/library/search_cursor.cpp)
returns 2 on a miss, excluding a match outside the interval.

## Reproduction

Run the import checks read-only from the repository root. Each checks
the single header and both linked callers, then requires complete
execution on both examples. The `Results` modules combine the symbolic
safety theorems with independent kernel-checked reachability witnesses.
The witnesses alone establish one execution. The open proofs and the
linked safety theorems do not rely on a fixed execution or a search limit.

```sh
lake build theseus Theseus.Library.RefArray.Results Theseus.Library.RefArray.Trace \
  Theseus.Library.Search.Results Theseus.Library.Search.Lifetime
python3 tests/ref_array_import.py
python3 tests/search_import.py
```

The [opt-in campaigns](../fuzz/README.md) vary the selected instances,
alias patterns, read indices, exchange counts, search positions and keys.
They compare four native observations with complete Theseus outcomes and
an independent oracle. Generated proofs use the public callers. The
proof audit requires the common body proof at linkage and rejects a
caller depending on it directly.

```sh
lake build Theseus.Logic
python3 fuzz/proof_campaign.py --check
EPHYRA_SEED=883236 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py refarray --boundaries
EPHYRA_SEED=997497 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py search --boundaries
```
