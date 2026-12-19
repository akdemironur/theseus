# Verify the link to a C++ header

A header is a library of definitions without an entry point. A source
file that includes it is an executable with its own `main`. Use separate
Lean names for each. Neither input needs a registry entry or Python.
Run the commands at the repository root after `lake build theseus Theseus.Header`.

```sh
cli=.lake/build/bin/theseus
out=$(mktemp -d)
header=examples/library/queue.hpp
client=examples/library/queue_b.cpp
"$cli" import "$header" "$out/Library.lean" --name Demo.lib --library --write
"$cli" import "$client" "$out/Client.lean" --name Demo.app --link "$header" --write
"$cli" import "$header" "$out/Library.lean" --name Demo.lib --library
"$cli" import "$client" "$out/Client.lean" --name Demo.app --link "$header"
"$cli" --link "$header" "$client"
```

The last command prints `ok 20`. Pass `--include DIR` once for each
additional include root, in search order, on both imports. The option
works with quoted includes and angle brackets. For execution put the
options before the client path. The ordinary executable importer still
requires `main`.

Compile the two files, then check their relationship.

```sh
for mod in Library Client; do
  lake env lean --root="$out" -o "$out/$mod.olean" "$out/$mod.lean"
done
LEAN_PATH="$out" lake env lean --stdin <<'LEAN'
import Theseus.Header
import Library
import Client

theorem link : Theseus.Header.Linked Demo.lib Demo.app := by
  constructor <;> first | rfl | decide
#print axioms link
LEAN
```

The [link relation](../Theseus/Header.lean) requires the exact function
and record prefixes, consistent constant-evaluation eligibility, unique
function and record names, no module globals and an entry point only in
the executable. The proofs `Header.Linked.function`, `.record` and
`.constant` transport successful function and record lookups and the
constant-evaluation check. Prove a library body for an arbitrary program
with these lookup facts. Each linked client can then supply the same
body proof through its own link. A link on its own says nothing about
the result of a call, safety or lifetime obligations.

## What is checked

* The [reader](../Theseus/Frontend/Header.lean) invokes Clang on the
  actual header and again on the including client. Each translation
  unit uses a single dump so declaration references share Clang IDs
  with their targets. `-MM` supplies the user dependencies and `-M`
  detects dependencies on system headers. The client must include the
  selected header and exactly its transitive user headers, in order.
  Extra declarations in the client's own source are allowed.
* The reader compares each explicit library declaration, including
  kind, name, mangled name and Clang type. It compares fields and
  method signatures in declaration order. Named namespaces retain
  qualified class names and mangled free functions. Using declarations
  let Clang choose the target, and the reader skips Clang's duplicate
  shadow trees. An abbreviated class type must resolve to a unique
  complete record. Constructor selection uses
  the owner and full constructor type. Ordinary calls must resolve to
  a definition. Implicit function template specializations already
  selected by the header retain their distinct mangled names.
* The [importer](../Theseus/Frontend/Import.lean) compares the full
  translated library bodies and layouts under injective declaration
  renaming. It numbers the library IDs before assigning the remaining
  caller IDs, so unrelated client declarations cannot shift field IDs.
  The linked term records the definitions from the including unit.
  The kernel checks literal agreement with the separate import when
  proving the link above.
* Read-only verification repeats both translations and compares every
  byte of the generated file, including the compiler version, target,
  language flags, ordered roots, declaration digest and SHA-256 of
  each input. It also checks definitional equality to the fresh term
  in Lean and rereads the inputs. Use `--write` only when deliberately
  refreshing files. Lake alone cannot detect changed C++ inputs.

Clang, the JSON translator, the printer and normalized names are part
of the source-correspondence trust boundary. This supports self-contained
headers within the existing frontend fragment. It does not implement a
general C++ linker, the One Definition Rule or a preprocessor equivalence
proof. Anonymous namespaces, incomplete record types, globals,
client-only template instantiations and unmodeled system facilities
are outside this mode. See the limited system projection below. Existing modes
for [standard headers](Frontend.md) and [named modules](Modules.md)
are unchanged. Project inputs use relative paths. External test trees
use names relative to the header, source or include directory. This
mode rejects dependency paths requiring Make escapes.

[The deterministic checks](../tests/header_import.py) exercise a
transitive header, separate overloads, a complete 42 example, a
caller-only edit and the kernel lookup lemmas. They reject stale
comments, edited call targets, changed flags, wrong header selection,
unresolved calls, incompatible signatures, conflicting method bodies
and missing or misplaced entry points. Both importer modes run without
Python on the command path.

## Borrowed queue and upstream probes

The checked-in [library](../Theseus/Library/Queue/Library.lean) and
[client A](../Theseus/Library/Queue/A.lean) and
[client B](../Theseus/Library/Queue/B.lean) use exactly these options.
The [link proofs](../Theseus/Library/Queue/Links.lean) are
`Theseus.Library.Queue.linkA` and `Theseus.Library.Queue.linkB`.
Use the read-only check below after `lake build theseus`.

```sh
python3 tests/queue_import.py
lake build Theseus.Library.Queue.Links
```

Fixed execution returned 0 and 20 respectively. Both explorations with
`--all` at the default node budget observed these results with
`incomplete nodes` (status 6). They cannot exclude additional results.

At `ea45a8e`, both [pinned ring-span-lite probes](LibraryProbes.md)
advanced past the include restriction to the namespace at
`ring_span.hpp:292:11`. Reproduce on that revision using the
following commands. A status 1 with `NamespaceDecl` is an unsupported
translation. There is no execution or verification claim for this stage.

```sh
(cd third_party/ring-span-lite && sha256sum -c SHA256SUMS)
inc=third_party/ring-span-lite/include
out=$(mktemp -d)
for source in window weighted; do
  .lake/build/bin/theseus import "examples/library/$source.cpp" "$out/$source.lean" \
    --name "Demo.$source" --include "$inc" --link "$inc/nonstd/ring_span.hpp" --write
done
```

Named namespace support moves both ring probes above to the
`ClassTemplateDecl` for `std11::conditional` at `ring_span.hpp:325:8`.
The [namespace regression](../tests/header_import.py) uses two classes
named `Cell` and two functions named `add`. The imported program and GCC
15.2 and Clang 22.1 at both optimization levels returned 42.

## Class and member template selection

The [concrete class reader](../Theseus/Frontend/Specializations.lean)
visits complete Clang specializations. It retains substituted type and
integral arguments in the qualified class key, including signedness
in the type parameter. It uses the compiler's selected method and
constructor IDs, mangled names, full types, field order, and bodies.
A dependent pattern, an unused method without a body or a declaration
stub supplies no executable definition. Parameter packs, virtual
functions in class templates and friend functions are excluded.

The [example header](../tests/header/fixed.hpp) uses class templates
with an unsigned capacity and a member function template. A header
function instantiates the three required class types and their selected
operations independently of the [caller](../tests/header/fixed.cpp).
The caller instantiates them again, using indices within each initialized
array. The [regression](../tests/header_import.py) checks the complete
link in Lean, including the member-template lookup, and rejects a new
capacity or a new member-template argument selected only by the caller.

```sh
.lake/build/bin/theseus --all --link tests/header/fixed.hpp tests/header/fixed.cpp
python3 tests/header_import.py
```

The complete model result is 42. All four GCC 15.2 and Clang 22.1
observations at C++20 `-O0` and `-O2` agreed. This is an import and
execution test. It does not prove behavior for arbitrary element types.
Without a separate source to select instantiations, both ring clients
now fail the declaration compatibility check. Their instantiated
specializations are missing from the standalone header.

### Independent instantiation source

For an unmodified template header, write a separate C++ file that includes
the header and uses the desired set of operations. Supply that file with
`--instantiate SOURCE` on the `--library` import and each `--link` import
or execution. Clang checks this file and materializes the concrete
declarations. The selector file's own definitions are excluded from
the imported program. The user's header remains the library input.

The [selection reader](../Theseus/Frontend/Selection.lean) permits each
client to instantiate a subset. It checks the transitive user headers,
preprocessed header prefix, classes, field order, overload identities
and signatures. Non-field IDs from the two Clang processes have separate
namespaces. Shared fields use the qualified class and field name.
The importer restricts the selected library to the client's instantiated
definitions, compares every translated body under ID normalization, and
links the full library ahead of the client. The selector path and digest
are included in freshness checks. The selector and callers must include
the library before other declarations. Template arguments and operations
used only by the caller must first be added to the selection.

[The regression](../tests/header_import.py) supplies an independent
source selecting methods on two capacities. Two clients of this common
library use disjoint method sets and direct field reads. Each link is
proved in the kernel and both model explorations are complete. An edit
to the selector, a method absent from the selected specialization, a
caller macro changing the header and use of the caller as the selector
are rejected separately.

The [upstream selector](../examples/library/ring_selection.cpp) asks for
the operations used by both real ring clients. Recheck the pin first.
The following probes reached the base of `std17::bool_constant<false>`
in the selected AST and failed with `unknown base class
'std::integral_constant<bool, false>'` at line 337 of the upstream header.
This is a missing standard type model, before executable body checking.

```sh
(cd third_party/ring-span-lite && sha256sum -c SHA256SUMS)
inc=third_party/ring-span-lite/include
out=$(mktemp -d)
for source in window weighted; do
  .lake/build/bin/theseus import "examples/library/$source.cpp" "$out/$source.lean" \
    --name "Demo.$source" --include "$inc" --link "$inc/nonstd/ring_span.hpp" \
    --instantiate examples/library/ring_selection.cpp --write
done
```

### Standard boolean tags

The [reader](../Theseus/Frontend/SystemHeaders.lean) can process user
headers with direct dependencies on `<type_traits>`, `<utility>`,
`<iterator>` and `<cassert>`. A header being on this list permits
Clang elaboration. Each executed facility still needs a model. The
frontend checks the `-H` include trace against `-M` and `-MM`, records
each selected system file by dependency order and basename, and hashes
the original bytes. An installation with different headers must
regenerate its imports. There is no arbitrary system-library execution
or modeling of hidden global constructors. The supported standard
headers are assumed to require no observable startup actions.

The target's Clang 22 JSON dump includes duplicate keys inside unused
system declarations from libstdc++. A byte scan over Clang's indentation
identifies root boundaries. The parser checks root locations, keeps the
user declarations and roots from `type_traits`, `bits/move.h` and
`assert.h`, then parses the selected trees strictly. The scan depends
on this Clang output convention.

The projection retains the compiler's actual complete
`std::integral_constant<bool, B>` records after checking they are
empty, trivial, trivially copyable and base-free. The interpreter uses
their implicit constructors and ordinary class memory. It accepts an
unnamed parameter by value only for the checked tag. The argument
prvalue supplies the object and the callee cannot name it. There is
no observable destructor. An abbreviated direct base step must name
`integral_constant` and have the checked target type. The static
`value` and conversion operators are excluded. Referencing an external
variable cannot silently become a local read.

```sh
.lake/build/bin/theseus --all --link tests/header/tags.hpp tests/header/tags.cpp
```

[The caller](../tests/header/tags.cpp) passes a derived temporary
through [the false tag](../tests/header/tags.hpp). Its model result
set is complete at 42. GCC 15.2 and Clang 22.1 at both optimization
levels also returned 42. The importer checks reject a named tag
parameter, a read of `std::true_type::value`, and `<iostream>`.
This change moves both upstream probes to the call operator of
`default_popper<int>` at line 407.

### Selected member operators and std::move

Linked headers support nonvirtual call, dereference, prefix increment
and decrement, equality and inequality operators. Clang's declaration
ID resolves each use to an imported member definition. Calls pass the
receiver and arguments through the ordinary call machinery. To avoid
choosing an order for side effects in an overloaded equality comparison,
the left operand must name a fixed object or be `*this`, optionally
parenthesized or implicitly qualified.

On this toolchain Clang treats `std::move` as a builtin. The reader
checks each selected single-argument specialization in libstdc++'s
`bits/move.h` by namespace, template, mangled name, type and implicit
builtin attributes. Only a reference to the checked declaration with
the same function type can lower to an xvalue cast. Its single glvalue
operand must have the result's object type. Translation retains the
function-call barrier to lifetime extension.

```sh
.lake/build/bin/theseus --all --link tests/header/operators.hpp tests/header/operators.cpp
```

The [header](../tests/header/operators.hpp) and
[caller](../tests/header/operators.cpp) exercise all six operators,
rvalue-reference overload selection, mutation of the original element
and a separate ordinary function called `move`. Complete exploration,
GCC 15.2 and Clang 22.1 at both optimization levels returned 42.
The controls reject postfix increment and a comparison with an
incrementing receiver. The upstream probes now require resolution
of the nested `ring_type` alias at line 1101.

For [move assignment](../tests/header/assignment.hpp), the linked
reader also accepts `destination = static_cast<T&&>(source)` between
fixed objects of the same type, including a dereference of an ordinary
named pointer on either side. Each pointer must already designate the
live object. The frontend excludes increments and calls in these operands,
and retains the stricter receiver check for comparison. See the
[assignment reduction](../DISAGREEMENTS.md#d71--assigning-through-named-object-pointers).
C++ sequences the right operand
before the left. Both operands here only designate existing objects,
so passing the receiver first in the model has no observable effect.
The [caller](../tests/header/assignment.cpp) checks the moved-from
state and self-assignment. Its complete result is 42. A function
call in either operand of the assignment is rejected.

### Concrete aliases

The [alias reader](../Theseus/Frontend/Aliases.lean) keeps class
typedefs and type aliases from the instantiated declaration. It uses
Clang's desugared types and follows the underlying type nodes for
reference and pointer aliases. This handles a reference result written
through a trait typedef while retaining the callee's lvalue result.
Alias names are local to each instantiation. A class's own alias may
use a shorter spelling with default template arguments only when its
record node points to the same declaration ID. The complete argument
list remains in the imported class key. Conflicting alias resolutions
and shadowing by a local alias are rejected.

```sh
.lake/build/bin/theseus --all --link tests/header/aliases.hpp tests/header/aliases.cpp
```

The [header](../tests/header/aliases.hpp) uses two concrete element
types, a default boolean argument, a trait, and member functions
returning references. The [caller](../tests/header/aliases.cpp)
returns 42 in complete model exploration and all four C++20 compiler
runs. Both upstream imports now reach the enabled `assert` in the
iterator equality operator at line 1060.

### Enabled assertions

The linked profile supports the glibc `assert` expansion emitted by
Clang 22. The test, its side effects, the conditional and the success
arm are translated as written. The failure arm must call the actual
external C declaration of `__assert_fail` from the system `assert.h`.
The reader checks the selected ID, function type, macro spelling
location and four inert diagnostic arguments. An ordinary direct
call does not meet these requirements. The importer reserves the
internal target `builtin:assert:abort` and rejects a conflicting
function definition.

Executing this target stops immediately with `Fault.assertion` at
the expansion location. It runs no cleanup or handlers. The profile
observes the failure and location, excluding diagnostic text, signal
handlers and OS process behavior. The CLI uses `abort` and status 7
for fixed execution. A complete `--all` report includes the abort
among the outcomes and returns status 0. A linked `--query` uses
`evidence` with `assertionFailure` to report whether the failure is
reachable, excluded or inconclusive. The kernel checks
`Theseus.assertion_observed_iff`. The Iris postcondition for every
fault is false, so a verified client must establish that all enabled
assertions succeed.

```sh
.lake/build/bin/theseus --all --link tests/header/assertion.hpp tests/header/assertion.cpp
python3 tests/header_import.py
```

The [fixture](../tests/header/assertion.hpp) increments its argument
inside the test. Its [caller](../tests/header/assertion.cpp) returns
42 under complete exploration and all four native compiler checks.
Changing the input to zero reaches exactly the assertion failure at
line 4, with no model UB or unsupported outcome. The same change in
the four native runs produced `SIGABRT` at that line. The two ring
imports now require support for `[[no_unique_address]]` at line 915.

### Trivial empty members and default arguments

The linked profile accepts one trailing `[[no_unique_address]]`
member in a standard-layout class with ordinary scalar peers and
no bases. The member must have a trivial, empty, standard-layout
class type with no fields or bases. The reader preserves the attribute
as an `overlap:` field identity. The x86-64 layout places it at
offset zero with zero additional bytes. The machine reserves a
separate member block, lifetime and cleanup action. Relative
pointer comparisons use owner offsets. Aliasing, reads and ownership
use block identities. Converting pointers to integer tokens is
excluded for these units.

A constructor may take a named empty parameter with a default
temporary when its only use is a trivial transfer into the overlapping
member. The default is checked both on the declaration and at the
call. The expression comes from the declaring header, even under a
caller in a different file. The fresh argument supplies the parameter
object. Its address cannot escape and its destructor is trivial.

```sh
.lake/build/bin/theseus --all --link tests/header/overlap.hpp tests/header/overlap.cpp
python3 tests/header_import.py
```

For [this counter](../tests/header/overlap.hpp), the regression
checks the compiler layout and proves two facts on a fresh import
in Lean. The class has size and alignment 4 and slots `(0,4)` and
`(0,0)`. Reservation in an empty memory gives blocks 2 and 3 for
the two members and byte offset 0 for both. The caller returns 42
in complete exploration and all four native checks. A nonempty
member, a second use of the parameter and pointer-to-integer
conversion are rejected.

The [upstream layout probe](LibraryProbes.md) reports size 32,
alignment 8, offsets 0, 8, 16 and 24 for the scalar fields, and
offset 0 for the empty popper. Both ring imports now reach the
iterator-valued result of `begin()` at line 619.

### Direct class results

A selected parameterless method can return a flat, trivially copyable
class with scalar fields through a single `return T(args...);`. The
frontend requires a trivial destructor, excludes bases and reference
fields, and rejects constructors and field initializers that use
`this`. The restriction prevents the constructor from publishing an
address that might differ after a trivial register transfer.

For a named destination the control machine moves the reserved
object into the return expression's scope. The kernel theorem
`Theseus.returnStorage_named` gives that transition for arbitrary
caller frames. For a materialization or a discarded value, the
constructor creates a fresh object. Registration follows successful
construction. The three successive scope exits transfer the result
with its cleanup to the caller. The exception barrier, if present,
surrounds all three exits. Named return value optimization and
nontrivial class transfers are outside this rule.

```sh
.lake/build/bin/theseus --all --link tests/header/result.hpp tests/header/result.cpp
python3 tests/header_import.py
```

The [client](../tests/header/result.cpp) checks a named iterator,
a reference with extended lifetime, a discarded result and immediate
dereference. Complete exploration and both compilers at both optimization
levels return 42. Controls reject an additional statement, a constructor
using `this` and a nontrivial destructor. Both upstream probes reach the
computed exception specification of `push_back` at line 716.

### Assignment traits in exception specifications

Clang emits a function type with a computed `noexcept` expression as
text. The linked importer accepts two additional exact expressions
when the corresponding system declaration is present. The traits
are `std::is_nothrow_copy_assignable<T>::value` and
`std::is_nothrow_move_assignable<T>::value` for a supported built-in
scalar. Both describe nonthrowing built-in assignment. The
projection requires the actual specialization in `type_traits`,
one public base `std::integral_constant<bool, true>`, no hiding
member and a checked boolean literal in the base's static
`constexpr` member. In units with system headers the importer
rejects user declarations named `std` to avoid ambiguous lookup.

```sh
.lake/build/bin/theseus --all --link tests/header/traits.hpp tests/header/traits.cpp
python3 tests/header_import.py
```

The [test](../tests/header/traits.cpp) reaches each selected overload.
The two imported functions have their barriers enabled. The complete
execution and both compilers at both optimization levels return 42.
An unmodeled trait expression and a namespace alias named `std` are
rejected. Both selected upstream clients now import. Fixed executions
return 20 and 50. Exploration reached those results but exhausted both
the 500,000 and 10,000,000 node budgets.

## Client calls implemented by a runtime

A proof for an extended machine can import explicit primitive calls from a
client with `--link HEADER --external SYMBOL`. Repeat the option for each
Clang mangled identity. For example, the two functions that operate on the
mutex in [parallel.cpp](../examples/library/parallel.cpp) appear below.

```sh
.lake/build/bin/theseus import examples/library/parallel.cpp \
  Theseus/Library/Concurrent/Program.lean --name Theseus.Library.Concurrent.program \
  --link examples/library/queue.hpp \
  --external _Z10lock_mutexv --external _Z12unlock_mutexv \
  --external _Z11start_firstR8IntQueueRi --external _Z12start_secondR8IntQueueRi \
  --external _Z10join_firstv --external _Z11join_secondv
```

Only a used, single, explicit `extern void` declaration in the client
qualifies. Parameters must be lvalue references. The usual attribute,
type and direct call checks still apply. Each mangled name must identify
a declaration without a definition. The included library must close
under the ordinary rules. The option list is part of the saved metadata.

The generated term contains the calls and omits bodies for these
symbols. The sequential CLI requires closed linkage. A proof about an
extended machine must match the symbols, arguments and call contexts
and give operational rules for these calls. Correspondence to the
[separate native runtime](../examples/library/parallel_runtime.cpp)
is an explicit assumption. Its source is outside the imported translation
unit. The [regression](../tests/parallel_import.py) checks the saved
translation, a fresh import and rejections for mismatched signatures,
identities and source changes.
