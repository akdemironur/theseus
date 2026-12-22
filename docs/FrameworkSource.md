# From a C++ declaration to a proof obligation

This traces the interfaces at `509b0b64bfcbb5d89ede1c4fb648d653248736f8`.
There are three separate questions. Is the saved translation fresh? Which
definition will the machine use? What does executing it guarantee? For
example, changing the body of `IntQueue::try_pop` can leave its name and
signature intact. The old translation then fails the first check. A fresh
translation can pass lookup and still require a different behavioral proof.

## Reproduce a lookup on the borrowed queue

After `lake build`, run these read-only checks from the project root.

```sh
set -eu
.lake/build/bin/theseus import examples/library/queue.hpp Theseus/Library/Queue/Library.lean --name Theseus.Library.Queue.library --library
.lake/build/bin/theseus import examples/library/queue_b.cpp Theseus/Library/Queue/B.lean --name Theseus.Library.Queue.clientB --link examples/library/queue.hpp
lake env lean --stdin <<'LEAN'
import Theseus.Library.Queue.Links
import Theseus.Library.Queue.Syntax
open Theseus Theseus.Library.Queue
example : clientB.funcs.find? (·.name == popName) = some Source.pop :=
  Source.pop_def linkB
example : clientB.records.find? (·.name == cls) = some Source.record :=
  Source.record_def linkB
example : clientB.funcs.find? (·.name == pushName) ≠ some Source.pop := by
  intro h
  have bad := List.find?_some h
  exact Bool.noConfusion (show false = true from bad)
#print axioms Source.pop_def
#print axioms linkB
LEAN
```

The third proposition refutes the wrong lookup. All three check declarations
without running the queue. [Calls](../Theseus/Library/Queue/Calls.lean)
then proves both branches. For example, `pop_empty` requires a live output
slot, a valid dispatch context, room for the private receiver and the
gathered receiver and reference. [The contract](../Theseus/Library/Queue/Contract.lean)
returns a success flag. An empty queue leaves the output untouched.
Otherwise the caller gets the first element in the output cell and
retains the tail in the queue. The [implementation](../Theseus/Library/Queue/Implementation.lean)
and the [final link](../Theseus/Library/Queue/Link.lean) discharge different
obligations. The latter combines that implementation with two open callers
and uses adequacy for their prefix guarantees. A reachable result needs
separate [witnesses](../Theseus/Library/Queue/Witness.lean).

## Which identities survive import?

1. [Header.read](../Theseus/Frontend/Header.lean) asks Clang for the
   dependencies and typed declarations of the header and its including
   client under the same ordered roots and target flags. It compares paths,
   bytes, declaration kinds, names, mangled keys, Clang types and field
   order. For an [independent instantiation source](HeaderImport.md#independent-instantiation-source),
   [Selection.restrict](../Theseus/Frontend/Selection.lean) selects the
   client's subset for comparison. The linked executable retains the full
   selected library first. The selection file's own definitions stay out.
2. [The index](../Theseus/Frontend/Types.lean) associates Clang IDs with
   resolved targets. [Expressions](../Theseus/Frontend/Expressions.lean)
   carry the selected call key, resolved variable or member identity,
   type, value category, casts and site. [Statements](../Theseus/Frontend/Statements.lean)
   retain the distinction between a sequence and a lexical block.
   [Records](../Theseus/Frontend/Records.lean) emit constructor initializers
   in field order before the body block. Their field lists include modeled
   base slots before the ordinary members. A free specialization call
   takes a `Step.specialization` transition to an ordinary call with the
   same key, operands and expression information.
3. [The native importer](../Theseus/Frontend/Import.lean) compares translated
   library bodies and layouts after consistent ID normalization. It reserves
   library IDs before assigning client IDs. It translates twice, checks the
   saved bytes in read-only mode, asks Lean to prove equality to the fresh
   term by reflexivity and rereads the inputs. Header mode records the
   compiler, flags, declaration digest and input digests. The original
   single-file mode records the source digest. Lake alone cannot see a C++
   edit. Clang, JSON translation, normalization, printing and input hashing
   remain in the [source correspondence trust boundary](LogicAudit.md#trust-boundary).
4. [Header.Linked](../Theseus/Header.lean) requires exact function and record
   prefixes, agreement about constant evaluation for header functions,
   unique executable keys, no module initialization, and `main` only in the
   executable. Its `function`, `record` and `constant` lemmas transport
   successful lookups to an arbitrary linked executable. A query that was
   unique by type alone in the header can acquire more matches in a client.
   The exact selected key is what transfers.

The kernel sees [Program](../Theseus/Syntax.lean). A declaration digest in
a comment detects staleness in the importer and provides no Lean projection
of the original declaration. Some useful distinctions follow.

| Selection | Available evidence at launch | Limit |
| --- | --- | --- |
| Free function or method | Exact `Func.name`, ordered parameters, result type, body, `nonThrowing`, separate `constantFns` membership. Methods bind `this` first as a pointer to the owning record. | `Param.isRef` combines lvalue and rvalue references. `Ty` erases cv qualifiers. A result type alone lacks the call expression's category. Keep the full overload key and actual use site. |
| Record and member | Qualified record key, ordered fields, destructor and virtual metadata. The [template reader](../Theseus/Frontend/Specializations.lean) retains concrete class arguments. | Ordinary field IDs can be normalized numbers. Selection and overlap modes can instead yield qualified `field:` or `overlap:` keys. A source spelling absent from the term requires additional frontend evidence. |
| Constructor or destructor | Constructor resolution uses owner and Clang signature. A translated nontrivial destructor has a key in `Record.dtor`. | A receiver and a void result alone cannot distinguish a constructor from a method. `ctorCode` and `constructorBody` interpret value initialization, braced calls and implicit construction. Trivial destruction can still end member lifetimes. |
| Local or formal | The same normalized ID occurs at the binding and its uses. [Memory.lookup](../Theseus/Memory.lean) searches active scopes from the inside out. | Shadowed declarations can share a spelling. Different invocations can bind the same formal to different objects. A declaration key cannot establish a live address, ownership or non-aliasing. |

The [named-module loader](../Theseus/Frontend/Modules.lean) follows a
different path. It resolves imported references against exports, gives
module functions distinct keys, and supplies ordered interface and importer
globals to `initial` through `moduleLink`. That path needs
[initialization reasoning](Modules.md). The [two-worker runtime](ThreadMachine.md)
also has separate obligations. Its explicitly declared external symbols
lack function bodies. [Cell.Entry](../Theseus/Library/Concurrent/CellSyntax.lean)
checks their absence alongside worker, guard and main definitions. Their
behavior comes from the scheduler and the stated primitive assumptions.

## What the proof must keep

[Control](../Theseus/Control.lean) uses the selected definition in
`enterFunction`. It checks argument count and constant evaluation,
binds values in parameter order and adds a barrier for a nonthrowing
function. `invoke` checks the receiver's active phase. `invokeVirtual`
also resolves the dynamic target. The [step relation](../Theseus/Semantics.lean)
distinguishes `.seq` from `.block`, schedules cleanup and handles exits.
Source sites matter even when a successful calculation never inspects them.
For example, `checked` includes the site in diagnostic outcomes.

An operand list in source order gives the inputs to `ArgumentOrder`.
The receiver stays first for methods. `gather` restores parameter order
from the actual evaluation permutation. Built-in assignment, short circuit
operators, braced construction, reversible binary operators, nested call
schedules, scalar regions and one-past equality each have their own
[choices](Evaluation.md). [Segment.next](../Theseus/Logic/Segment.lean)
requires every allowed successor to contribute the same observation prefix
and eventually reach the common endpoint with the specified remaining word.
Where observations or destinations differ, [wp_next](../Theseus/Logic/WP.lean)
can pass each successor and its own updated word to its continuation.

For example, `cpp_read_step` for addition checks all three fields of
[`Source.Ordinary`](../Theseus/Logic/Scalar.lean) by reflexivity. The
binary plan must match, and neither a call tree nor a scalar region can
introduce another schedule. The two read proofs each preserve the store.
`Reads.add` requires the sum to fit, and `Eval.binary` covers both orders.
If a subexpression makes a call, failure of one of these checks leaves
the corresponding scheduling problem open.

## What authors currently repeat

| Example | Required evidence | Handwritten reconstruction at launch |
| --- | --- | --- |
| [Integer reference](../Theseus/Logic/SourceMode.lean) | [RefSpec.prove](../Theseus/Logic/RefSpec.lean) checks a direct non-method `int f(int&)` lookup with a block body and `nonThrowing = false`. Arithmetic bounds and both branch implications remain real premises. | `cpp_function` already infers the formal and body by unification. The [tutorial caller](../Theseus/Library/Tutorial/ClientSyntax.lean) still constructs declarations, casts, reads, sites and the exact entry state. |
| [Borrowed queue](../Theseus/Library/Queue/Syntax.lean) | Output reference identity, field order and types, bounds, both exits and receiver retirement. | The proof writes each field and expression again. [ClientSyntax](../Theseus/Library/Queue/ClientSyntax.lean) predicts normalized IDs from declaration order and computes columns from expected branch polarity. |
| [Unique owner](../Theseus/Library/Unique/Syntax.lean) | Distinct overloads, receiver identity, the move source, self-assignment branch, destructor key and exception barriers. | The proof recreates the move initializer, deletion, null casts, formal IDs and locations. |
| [Range reversal](../Theseus/Library/Reverse/Syntax.lean) | Exact loop, variable bindings, direct dispatch and distinct declarations. | A parameterized site function still needs the line and column of each expression, down to the column delta for a subscript. |
| [Cursor and pointer search](../Theseus/Library/Search/Syntax.lean) | Operator signatures, specialized types and field identities, fresh local bindings, short circuit and loop bodies. | [Search.selected](../Theseus/Library/Search/Translation.lean) computes ID strings by specialization index. [RefArray.selected](../Theseus/Library/RefArray/Translation.lean) uses a separate literal table. Both check the resulting lookups, including controls against mixed bindings. |

The numerical IDs, positions, instruction lists and argument permutations
can be obtained from the selected term and proved rules. Their relationships
still need checking. A change in formatting requires freshness verification
and re-elaboration on the new term. A change to the computation requires
checking the original contract again. Existing [header controls](../tests/header_import.py)
separate stale inputs, an edited overload key, changed signatures,
conflicting bodies and unselected specializations.

## Development cases for declaration selection

Use the award header and Trial programs from the launch tree, generated
variations of a scalar update, and [a separate header](../tests/framework/stamp.hpp)
with its [caller](../tests/framework/stamp.cpp). Retain the launch queue
and search signatures as fixed compatibility checks. The extra case is
development work and cannot qualify for transfer.

The constructor initializes the change to four. The inner `mark` becomes
seven. The outer `mark` is still seven when the inner scope ends, then
becomes eleven. The reference overload also returns eleven. The nullary
overload reads four. Thus the caller returns 26 and cleanup follows the
reads. All operands are initialized, the sums fit and the independent
reads permit either evaluation order. A reference to the shadowed local
does not survive the block. Acceptance requires the selector to distinguish
the two overloads, identify the receiver and field, retain the two distinct
declarations and expose the constructor and destructor bodies. Executing
the caller checks the prediction separately.

```sh
.lake/build/bin/theseus --all --link tests/framework/stamp.hpp tests/framework/stamp.cpp
```
