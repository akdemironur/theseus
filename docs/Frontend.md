# Clang translation

## Which parts of Clang's AST influence execution?

[BRiCk](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-brick/README.md)
separates C++ syntax from the definitions of its semantics.
[cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
translates an entire translation unit under given compiler flags. Here Clang
elaborates one source file for C++20 and the x86-64 Linux target. A Lean reader
checks the JSON tree against an allowlist and builds the project's own AST.
Neither reference project is a dependency.

Keep declaration identity, reference binding, type, category, implicit loads and
conversions. For example, passing `x` to an `int&` parameter preserves the object,
while passing it to an `int` parameter normally adds an lvalue-to-rvalue conversion.
An assignment itself yields an lvalue. Block boundaries and materialization can
change lifetimes, so a node with cleanup effects cannot simply be dropped as if
it were parentheses. See C++20 draft N4861
[[basic.lval]](https://timsong-cpp.github.io/cppwp/n4861/basic.lval),
[[conv.lval]](https://timsong-cpp.github.io/cppwp/n4861/conv.lval),
[[dcl.init.ref]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref) and
[[class.temporary]](https://timsong-cpp.github.io/cppwp/n4861/class.temporary).
The frontend is outside the proof. In particular, Clang JSON is version-sensitive
and its declaration IDs are meaningful only within the current dump.

The [importer](../Theseus/Frontend/Import.lean) numbers declarations and
references in the program tree before printing it. For example, the symbol
`_Z2f0x` for `f0(long long)` contains `0x`. It keeps its spelling, as do
file names, type names and field keys. Linked imports reserve the header's
numbers before numbering the caller.

[Scalar regression checks](../tests/frontend.lean) inspect both reference
results and calling conversions. They also check that exchanging summands
preserves the division node, its site and its enclosing handler. The
inductive [region grammar](../Theseus/Evaluation.lean) begins after
this translation. The raw AST access check conservatively rejects
unsequenced writes against reads or other writes, including writes in
arguments of opposing calls. Calls in the two operands can still modify
the same object in their bodies. Two arguments of one call have a separate
parameter-initialization rule. See [the evaluation assumptions](Evaluation.md).

## Which integer conversions are checked independently?

The [integral checks](../Theseus/Frontend/Integral.lean) run while Clang's
tree still distinguishes `long` from `long long`. On Linux LP64 the two
types share a width, but have different conversion ranks. For example,
`long long` has higher rank than `unsigned long` and cannot represent its
entire range. Adding them must produce `unsigned long long` in either order.

Lean checks the promotion and common-type tables against rank and range
rules for `bool`, `unsigned char`, and the signed and unsigned versions of
`int`, `long` and `long long`. The reader checks the operand loads, implicit
casts, result types and value categories for this fragment. Comparisons
produce `bool`. A conditional can preserve a common lvalue. A shift promotes
the operands separately. Compound assignment has an object type and a
computation type. The reader rejects a computation that requires a different
left-hand machine type.

The [matrix](../tests/integral_conversions.py) generates Clang expressions,
compares their translation with an independent LP64 calculation and removes
or changes conversions to test rejection. This is a check of selected tree
shapes. Clang's declared types and the correspondence with the original
source remain assumptions. See the [clause index](ClauseCoverage.md).

## How are class calls and cleanup boundaries recovered?

For a direct call the frontend resolves the selected declaration ID to its
mangled definition name. For object construction Clang 22 supplies the selected
signature and class, so the frontend indexes constructors by that pair. It
preserves braced sequencing and emits field initializers in declaration order,
even when written in another order. A member function receives a distinguished
`this` pointer before its explicit arguments. Each aggregate element
initializes its own destination before the next element is evaluated.
[The object-model work of Ramananandro](https://gallium.inria.fr/~tramanan/cxx/)
motivates distinguishing the complete object from its members, including while
constructing and destroying it. The C++20 checks here use N4861
[[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[[class.copy.ctor]](https://timsong-cpp.github.io/cppwp/n4861/class.copy.ctor),
[[class.dtor]](https://timsong-cpp.github.io/cppwp/n4861/class.dtor) and
[[expr.call]](https://timsong-cpp.github.io/cppwp/n4861/expr.call).

The translator keeps full-expression cleanup, materialization and direct
lifetime extension separate. An automatic annotation must name the local
being initialized. Constructor results bound to a local
and directly extended temporaries transfer to the destination scope. A
temporary used as an ordinary argument expires after the enclosing full-expression.
The frontend can insert that boundary even when Clang omits cleanup metadata.

An automatic `MaterializeTemporaryExpr` whose `extendingDecl` matches
this local becomes `Expr.extended`. This includes materializations in
braced reference members of an aggregate, nested aggregates and array
elements. The same spelling in another scope has a different declaration
ID. Ordinary materializations remain explicit casts. Only an evaluated
branch can register a cleanup. See the [mixed argument test](../tests/extended_members.cpp).

For an automatic aggregate result or a local reference the frontend follows
[typed initialization paths](../Theseus/Binding.lean). A by-value slot
continues the result path. A braced reference slot starts a glvalue path.
The latter can reach a materialization through a non-reference member
or built-in array subscript. The field's declaration identity matters
because looking only at the expression type erases reference qualification.
Only a direct array decay can cross the subscript. The index, a pointer,
an ordinary call and a reference field access stop the search. If Clang
gave no owner and a full-expression duration, the path can supply the
missing extension. See [D41](../DISAGREEMENTS.md#d41--same-type-aggregate-prvalues-lost-a-reference-member-lifetime).
A conflicting owner or ambiguous class prvalue comma receives a diagnostic.
A reference member initialized from a temporary by a default member
initializer remains excluded. See [CWG 2669](https://cplusplus.github.io/CWG/issues/2669.html).

## When are parentheses aggregate initialization?

Clang supplies `CXXParenListInitExpr` when aggregate initialization
applies. `CXXConstructExpr` still names a selected constructor.
For class aggregates, `Expr.aggregate` distinguishes braces from
parentheses. Explicit elements include Clang's conversions, so a
narrowing conversion allowed with parentheses survives translation.
The same-type list shortcut applies only to braces. A direct reference
element of a parenthesized class keeps its argument temporary only
through the full-expression, even if a reference extends the outer
result. A by-value element can itself be braced and extend a separate
temporary. [The binding rules](../Theseus/Binding.lean) follow the
actual sequence of fields.

For local arrays the compiler supplies the completed extent, including
for `int a[](40, 2)`. `array_filler` contains the implicit initializer
first, followed by the explicit prefix. A complete list can instead
use ordinary children. Both spellings lower to the existing ordered
array nodes. We use the [CWG 2708 correction](https://cplusplus.github.io/CWG/issues/2708.html)
to N4861 [dcl.init]/14. A parenthesized `new[]` list keeps its
explicit prefix separate from the runtime bound, just like braces.

A local reference starts in the glvalue context. The two value operands
of a glvalue conditional can both have a qualifying path. The machine
executes just one. The left operand of a comma, a condition and a call
argument receive no such path. A prvalue scalar conditional may require
a new materialization of the result even when one operand names a member.
The intervening load ends the path to the member's containing object.
A derived-to-base conversion preserves a qualifying glvalue. See
[the examples and reductions](../DISAGREEMENTS.md#d43--a-reference-can-select-an-existing-object).

## How do member defaults and heap construction change initialization?

A member default runs in the context of the new object, so it can read an
earlier initialized field through `this`. The translator follows Clang's
`CXXCtorInitializer` selection, including `CXXDefaultInitExpr`. An explicit
member initializer suppresses the default and any side effects it would have
had. For classes with member or base subobjects, Clang's generated constructor
body supplies the selected default, copy or move constructor of each subobject.

Defaulting a special member can leave it deleted. For example, if `D`
has only a constructor taking an `int`, a class `X` containing `D d;`
can still define `X(int n) : d(n) {}` alongside a deleted `X() = default;`.
Clang reports an explicit `= delete` with `explicitlyDeleted` and a
defaulted member defined as deleted with `explicitlyDefaulted` set to
`deleted`. The reader excludes both from callable definitions and
lookup tables. A default member initializer alone cannot supply a
body for a deleted constructor.

Clang performs overload resolution before translation and rejects uses
that select a deleted function. A defaulted move constructor defined as
deleted is ignored during overload resolution, so an rvalue can still
select a viable copy constructor. The reader keeps that selected copy.
See N4861
[[class.default.ctor]/2](https://timsong-cpp.github.io/cppwp/n4861/class.default.ctor#2),
[[class.copy.ctor]/10](https://timsong-cpp.github.io/cppwp/n4861/class.copy.ctor#10),
[[class.dtor]/7](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#7) and
[[dcl.fct.def.delete]/2](https://timsong-cpp.github.io/cppwp/n4861/dcl.fct.def.delete#2).

Clang marks a value-initialization that first zero-initializes the object
with `zeroing`. The reader requires an unambiguous implicit or defaulted
default constructor with no arguments. When Clang omits the generated
body, the `zero` operation requires its `defaultCtor.trivial` evidence.
When Clang supplies a generated body for a nested object, `zero:` followed
by the mangled name requests zero-initialization before that body runs.
For a class with only scalar and reference fields or scalar arrays,
`zero:default.Owner` requests the same preliminary zeroing before the
generated `default.Owner` body. Both default and value initialization
use this one body in declaration order. A `fieldDefault` statement
starts the lifetime of an omitted scalar or scalar array without writing
a value. This preserves any preliminary zeroes. An explicit member
initializer or an in-class default uses `fieldInit` instead.

The zero phase covers member objects, array elements and base subobjects,
including shared virtual bases. A member's own user-provided constructor
can observe the resulting zeroes. Plain default initialization has no
such preliminary phase. The reader preserves temporary bindings, no-op
casts and comma expressions. The machine forwards the destination through
these wrappers and the right operand of a comma expression. Independent
temporaries and constructor locals retain their own initialization rules.

For an aggregate, explicit elements run in the caller's scope. The
record stores the remaining member initializers by form and prefix
length. After the first defaulted member, Clang can place an implicit
value-initializing constructor at the declarator's source location.
Parentheses cannot contain designators. Braces still require evidence
that every later element was omitted. They
run with the new object as `this`, sharing the caller's full-expression.
This preserves earlier member values in `E e{41, e.n + 1}` and keeps
temporaries in a default member initializer alive through the last
element. Each member initialization in a constructor has its own
cleanup boundary. Clang 22 can attach a cleanup to the default
expression used in both contexts. The reader moves that boundary out to
the enclosing full-expression for aggregate elements, including array
elements. A later explicit element after a defaulted one is rejected.
See N4861 [[intro.execution]/3–5](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#3),
[[class.temporary]/4](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#4)
and [the cleanup regression D28](../DISAGREEMENTS.md#d28--a-default-member-initializer-destroyed-a-temporary-too-early).

Under N4861
[[dcl.init.list]/3.2](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#3.2),
an aggregate initialized from one prvalue of its own type takes that
prvalue as the initializer of the whole object. The reader keeps the
child expression directly. A different member type still initializes
the aggregate's first field. Glvalue copies and moves keep the constructor
selected by Clang. The corresponding single-prvalue list form for a
non-aggregate is excluded when Clang supplies no selected constructor.
The wording in [dcl.init.list]/3.7 and the elision performed by compilers
are the subject of [CWG issue 2311](https://cplusplus.github.io/CWG/issues/2311.html).

For `new T(args)` with a class type, the constructor subtree stays inside
the allocation expression. For local and heap arrays of class objects,
the AST holds an explicit prefix and an optional expression evaluated
afresh for each remaining element. Clang may store that expression first
in its JSON `array_filler` list. A dynamic array size stays in the outer
`new` expression so its effects occur once. For N4861
[[expr.new]/9.1](https://timsong-cpp.github.io/cppwp/n4861/expr.new#9.1),
the reader removes only the outer implicit integral conversion to LP64
`size_t`. Thus `int n = -1` fails the signed check. In
`new int[static_cast<unsigned long>(n)]` the user conversion survives
and produces a large unsigned value outside the model's capacity.
Unsigned arithmetic inside the bound is preserved too. Clang diagnoses
ill-formed constant lengths. The machine checks dynamic ones, including
the [CWG 3011](https://cplusplus.github.io/CWG/issues/3011.html) correction
for explicit parenthesized clauses. The `delete` expression keeps
the operand type and the distinction between scalar and array deletion.
See N4861 [[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[[dcl.init]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init),
[[dcl.init.aggr]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr)
and [[expr.new]](https://timsong-cpp.github.io/cppwp/n4861/expr.new).

## When does a local get storage?

An automatic scalar, pointer or one-dimensional scalar array declared
without an initializer becomes an `uninit` statement. It reserves
the named storage. The next step is `initLocal` for a scalar or
`defaultArray` for an array. The [empty braced array](../examples/default_cells.cpp)
instead uses `arrayDecl` followed by `fillTail`. A later assignment
can provide its first value, including through a pointer or reference.
Reading an indeterminate value in the supported types gives a diagnostic.
See N4861 [[dcl.init]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init)
and [[basic.indet]](https://timsong-cpp.github.io/cppwp/n4861/basic.indet).

The name of a local is in scope in its initializer. A `decl` statement
reserves storage for an ordinary scalar, pointer or class object first.
A call in `int x = save(&x)` can save the address before returning the
initial value. A read or write through that address before initialization
finishes is a lifetime violation. A constructor receiving `&obj` can
compare it with `this`. The reader preserves the result object through
parentheses, temporary binding, a no-op class cast, the right side of a
comma expression and conditional branches that construct the result.
A conditional can also have one throw arm, which unwinds without
creating a result object.
Numeric constant evaluation reserves the corresponding local in its own
store. A reference declaration still binds an existing object.

In `int a[]{40, a[0]+2}`, the first element already contains 40 when
the second initializer reads it. Each ordinary built-in array with an
explicit initializer uses an `arrayDecl` statement. The interpreter
binds storage for this invocation before the first element runs, so a
recursive call gets a fresh array. It retains the surrounding cleanup
boundary even for a temporary with a trivial destructor. Earlier class
elements can be read in the same way. During list initialization, reading
or writing a later element before its lifetime begins is a lifetime
violation. This differs from a read of an indeterminate value after a
declaration such as `int a[2]`. See N4861
[[basic.life]](https://timsong-cpp.github.io/cppwp/n4861/basic.life).

Clang may label the early use of `a` with an unknown outer bound. The
reader takes that bound from the completed local declaration only for
a direct, possibly parenthesized use of the same declaration ID. It
checks the referenced declaration's completed type, the leaf type and
every inner bound. The extension applies to ordinary automatic built-in
arrays. Reference declarations bound to themselves and self-references
in the restricted `std::array` model remain excluded.
See N4861 [[basic.scope.pdecl]](https://timsong-cpp.github.io/cppwp/n4861/basic.scope.pdecl)
and [[dcl.init.aggr]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr).

## How are union members selected?

The index stores named union declarations separately from ordinary
records. Each field must be a named, unqualified `int` or `unsigned int`.
A direct automatic declaration accepts default construction or one
aggregate list. The selected `field.id` on Clang's `InitListExpr` matters
for positional, designated and empty lists. In `U u{};` Clang can supply
that ID with no child, in which case the frontend supplies the first
field's zero. In `U u;` the trivial default constructor leaves no active
member. The [translation tests](../tests/frontend.lean) check field IDs,
separate owners and cleanup wrappers.

The reader translates an lvalue-to-rvalue conversion of `u.x` and a
discarded direct built-in `u.x = rhs;` statement. It preserves the
declaration ID of the owner and the selected field. Parentheses around
the read are allowed. Other designators, references, address-taking,
compound assignments, assignment results, copies, arrays of unions,
nested unions, explicit special members, default member initializers
and cv-qualified owners remain unsupported. A mixed-type union rejects
any assignment whose RHS mentions that owner. This conservative check
also rejects some legal self-reads. It avoids inferring compatible
overlap under [[expr.ass]/7](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#7).
Read into a separate scalar first to avoid the overlap question.
The [runtime checks](Memory.md#which-union-member-can-be-read) enforce
the lifetime of the selected field.

## How are multidimensional arrays represented?

Built-in local and member arrays retain their element type and every
positive static extent. For example, `int a[2][3]` has two elements,
each an array of three integers. A list of rows carries the explicit
prefix and a repeated initializer for any remaining rows. At the final
dimension the reader distinguishes scalar lists from class constructors.
Clang omits the initializer for a default-initialized scalar array.
The reader emits `fieldDefault` for an omitted member in a constructor
body and an empty row sequence without a filler for a multidimensional
local. In both cases the rows exist and the scalar slots retain their
prior state, usually indeterminate. An empty initializer list requests
zeroes. A partial list supplies a prefix and the machine zero-initializes
the remaining scalar slots. This distinction also applies to in-class
initializers and to the zero-initialization phase of a defaulted constructor
whose members are scalars or scalar arrays.

Clang sometimes gives a single default constructor expression the type
of the entire class array. The reader recovers the leaf constructor and
wraps it in one repeated initializer per dimension. Explicit lists use
Clang's grouping into rows, including when source braces are elided. The
machine constructs each element in its destination in index order, so a
later initializer may read an earlier element. If construction throws,
only completed elements require destruction. The containing aggregate
uses the same direct initialization path as other nested objects.

In `new int[n][3]{{2}}`, the outer allocation count is the expression
`n`. Clang may give the initializer type `int[1][3]` because there is
one explicit row. Other forms can have an empty or zero outer extent.
Only the immediate initializer of `new[]` accepts those bounds. Each
inner bound must agree with the result pointer's row type. The reader
keeps the runtime count, explicit rows and repeated initializer separate.
The count is evaluated once, before the row initializers. For a
[fixed zero outer bound](../examples/empty_rows.cpp), Clang can leave
out the row filler entirely. No row initializer is needed in this case. Plain
`new int[n][3]` leaves the scalar elements indeterminate, while a
trailing `()` or `{}` requests zero-initialization. An omitted source
bound in `new int[][3]{{2}}` uses the count inferred by Clang.
See N4861 [[expr.new]](https://timsong-cpp.github.io/cppwp/n4861/expr.new)
and [[dcl.init.aggr]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr).

An array-to-pointer conversion removes exactly one extent. In the example
above, `a` decays to `int (*)[3]`, `a[0]` decays to `int *`, and `&a`
has type `int (*)[2][3]`. References preserve every bound and the
identity of the array, including in parameter, field and result types.
The reader separates the result bounds after a function declarator from
any bounds in its parameter list. See N4861
[[dcl.array]](https://timsong-cpp.github.io/cppwp/n4861/dcl.array),
[[conv.array]](https://timsong-cpp.github.io/cppwp/n4861/conv.array),
[[expr.sub]](https://timsong-cpp.github.io/cppwp/n4861/expr.sub)
and [[dcl.init.ref]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref).

When binding a reference to a temporary array, a row or a scalar element,
the reader checks which declaration Clang identifies as extending its
lifetime. For example, `const int (&a)[2] = {0, 42}` materializes a
two-element array that lives as long as `a`. The same rule applies
through built-in subscripting and member access on a temporary owner.
See N4861 [[dcl.init.list]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list),
[[conv.rval]](https://timsong-cpp.github.io/cppwp/n4861/conv.rval)
and [[class.temporary]](https://timsong-cpp.github.io/cppwp/n4861/class.temporary).

For an implicitly generated copy or move, Clang uses `ArrayInitLoopExpr`.
The reader checks that the source is the same member of a constructor
parameter and that each nested loop indexes the row selected by its
parent. A single Lean statement records that source, its category and the
selected element operation. A move of the owner can select a copy constructor for
an element that has no move constructor. The machine evaluates the source
once and consumes fuel as it visits each element in order. The translated
tree has the same number of nodes for an array of two or 100,000 elements.
Array assignment operators remain outside the fragment. See N4861
[[class.copy.ctor]](https://timsong-cpp.github.io/cppwp/n4861/class.copy.ctor),
[[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[[class.temporary]](https://timsong-cpp.github.io/cppwp/n4861/class.temporary)
and [[except.ctor]](https://timsong-cpp.github.io/cppwp/n4861/except.ctor).

## How are base paths and virtual calls represented?

Each class records its virtual bases once, in depth-first construction
order, followed by direct nonvirtual bases in declaration order and then
ordinary fields. The synthetic IDs `virtual:V` and `base:B` distinguish the
two kinds of subobject. Base initialization uses the same statements as
member initialization. Only the most-derived constructor initializes the
shared virtual bases. Clang's derived-to-base conversion records the path,
including virtual steps. A nonvirtual diamond has two distinct paths to
the repeated base. A virtual diamond converges on the shared subobject.

Clang selects overloads statically. Each class records the virtual methods
it declares, keyed by name, parameter types and method cv/ref qualifiers.
An inherited key makes a matching declaration an override even when the
source omits `virtual` and `override`. Virtual destruction is inherited too.
An unqualified virtual call carries the statically selected mangled name
with a `virtual:` prefix for dynamic lookup. Explicit qualification such as
`p->B::f()` requests the named implementation directly. Clang 22's JSON
omits this qualification flag, so the reader inspects the source range and
rejects macro expansions and ambiguous spellings at that point. Covariant
returns and downcasts are excluded. See N4861
[[class.mi]](https://timsong-cpp.github.io/cppwp/n4861/class.mi),
[[class.virtual]](https://timsong-cpp.github.io/cppwp/n4861/class.virtual)
and [[class.cdtor]](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor).

## Which exception constructs reach the machine?

A throw expression carries an `int`, a supported class prvalue, or no
operand for rethrow. A class operand must be a directly constructed
`E(...)` or `E{...}`. The reader checks the original expression shape
before removing parentheses, functional casts and temporary wrappers.
Clang can insert an outer prvalue construction around `throw e` or a
move from a named object. That shape and explicit copies such as `E(e)`
are rejected.

The class must have no bases, only supported non-reference scalar or
pointer fields, and an implicit trivial copy constructor with a const
parameter. The reader checks Clang's `definitionData`, including its
`simple` flag. It rejects user-declared copies, user-declared move
operations, deleted or unresolved candidates and missing evidence.
This is a sufficient condition for the hypothetical lvalue copy in
N4861 [[except.throw]/5](https://timsong-cpp.github.io/cppwp/n4861/except.throw#5)
within this subset. [D35](../DISAGREEMENTS.md#d35--the-hypothetical-copy-of-a-class-exception)
explains why a successful parse alone is insufficient.

A try statement preserves the source order of the handlers. A handler
can bind an `int` by value or by lvalue reference, including a const
reference. It can also bind the exact class as `E&` or `const E&`, or
catch all exceptions. Requiring base-free thrown classes avoids silently
missing an applicable public base handler. Clang provides a declaration ID
even for an unnamed typed parameter. The frontend records nonthrowing
function types, including destructor specifications. It accepts plain
`noexcept`, simple true or false forms and `throw()`. Computed exception
specifications and function try blocks are excluded. The machine handles
unwinding, including destruction of completed subobjects and array
elements when construction fails. See N4861
[[expr.throw]](https://timsong-cpp.github.io/cppwp/n4861/expr.throw),
[[except.handle]](https://timsong-cpp.github.io/cppwp/n4861/except.handle),
[[except.spec]](https://timsong-cpp.github.io/cppwp/n4861/except.spec)
and [[except.ctor]](https://timsong-cpp.github.io/cppwp/n4861/except.ctor).

## How are floating values and representation casts preserved?

On the x86-64 Linux target the reader maps `float` to binary32 and `double`
to binary64. It retains Clang's round-tripping decimal spelling of the
target value, even for a hexadecimal source literal. Lean parses the
spelling as a rational and rounds to the destination format. Unary minus
stays separate, which preserves negative zero. Clang receives
`-ffp-contract=off`. The reader rejects nondefault floating options in the
tree, nonfinite literal spellings and `long double`. It preserves arithmetic
conversions and distinguishes them from `__builtin_bit_cast`. That builtin
reads the operand object and reinterprets its representation. The supported
pairs are `unsigned int` and `float`, and `unsigned long` and `double`,
in either direction. See N4861
[[lex.fcon]](https://timsong-cpp.github.io/cppwp/n4861/lex.fcon),
[[conv.fpint]](https://timsong-cpp.github.io/cppwp/n4861/conv.fpint)
and [[bit.cast]](https://timsong-cpp.github.io/cppwp/n4861/bit.cast).

## How do specializations and constant evaluation interact?

For free function templates Clang elaborates concrete functions. It places
implicit specializations under the template and explicit specializations
among the top-level declarations. Only the concrete definitions enter the
program. A specialization call identifies the selected mangled function,
including its substituted parameter and result types. The reader also
accepts integer and boolean literal substitutions for non-type parameters.
The [linked header profile](HeaderImport.md#class-and-member-template-selection)
also imports selected class and member template instantiations.
[Generic proofs](Generic.md) cover the checked reference arrays and
first-match algorithms. Parameter packs remain outside this profile.

The program records the names of defined free `constexpr` functions. The
same function body can execute during constant evaluation and at runtime.
A local numeric `constexpr` declaration preserves its initializer tree and
starts constant evaluation in Lean. The builtin
`__builtin_is_constant_evaluated()` reads the active context. No folded
function result from Clang supplies the value. Clang remains responsible
for rejecting ill-formed constant expressions.

A const integral local without `constexpr` may also require constant
evaluation. The reader recognizes a declaration referenced by a constant
non-ODR use in Clang's AST. When a translation unit observes the evaluation
context, the reader conservatively rejects other potentially ambiguous
const integral or reference initializers that contain calls. Immediate
functions, `if constexpr` and class-valued constant locals are excluded.
See N4861 [[temp.inst]](https://timsong-cpp.github.io/cppwp/n4861/temp.inst),
[[expr.const]](https://timsong-cpp.github.io/cppwp/n4861/expr.const)
and [[meta.const.eval]](https://timsong-cpp.github.io/cppwp/n4861/meta.const.eval).

## What reaches Lean from standard headers?

The library fragment allows `<array>`, `<atomic>`, `<thread>` and `<new>` includes,
a single `main` and line comments. Clang checks the program against the
installed C++20 headers in syntax-only mode with `-pthread`. For a file
with only `main` after the includes, the reader uses `-ast-dump-filter=main`.
The filter also matches unrelated names containing the substring `main`.
The reader selects exactly one function named `main` in the input file
and checks the source on both sides for omitted declarations.

A file including only `<new>` may also define named top-level classes
or structs before `main`. The reader requests one unfiltered JSON dump
so declarations and their uses share the same Clang IDs. It excludes
header and implicit roots, checks each definition's byte range and
requires just the terminating semicolon, whitespace and line comments
between definitions. An extra global, helper function or declaration
after `main` is rejected.

Both paths check definition bodies for additional directives, including
the `%:` spelling of `#`. They conservatively reject line splices in code.
When a block comment could hide a directive from the line-comment check,
as in `/* // */ #define N int`, the reader checks the original body.
This can also reject harmless directive markers in comments. The frontend
trusts Clang and the selected headers. It never executes a native copy
of the input program.

For [scalar placement](../examples/replacement.cpp) the reader requires
an explicit `<new>` include and `::new (&x) int`, `int(expr)`, `int{expr}`,
`int()` or `int{}`. The Clang JSON lists the initializer first. The
reader checks the global non-allocating new and delete signatures and
the implicit conversion of `&x` to `void*`. It keeps the destination's
declaration ID, result type, category, source location and typed
initializer in `Expr.place`. Conversions, selected branches, side effects
and [exceptions](../examples/placement_retry.cpp) run after storage
reuse. The initializer does not extend temporary lifetimes through the
new-expression. An omitted initializer has no `initStyle` and only the
placement argument. It becomes `none`. Empty parentheses or braces
carry an explicit initializer and produce zero. Recursive reuse of
the [same pending slot](../tests/placement_reference_pending.cpp) is
outside this subset even when the second operation uses another reference.

The pseudo-destructor call `x.~I()` for a local alias `using I = int`
needs no header. It becomes `Expr.endInt`. Both operations accept an
ordinary mutable automatic `int` in `main` or a named local `int&`
bound to an eligible declaration. The check visits declarators in order
before cv erasure. It follows chains of names and parentheses and requires
both arms of a conditional lvalue to qualify. The condition remains in
the initializer. The [selected reference](../examples/placement_reference.cpp)
retains its own declaration ID until execution. A typedef spelling for
the variable, casts, pointer indirection, parameters, array elements,
handler bindings and range bindings are outside the subset. The conflict
check treats both operations as writes, including when the other
operand reads through a pointer. See [storage and aliasing](Memory.md#what-survives-a-scalar-replacement).

For [class replacement](../examples/class_replacement.cpp), the reader
checks the same global placement signatures and conversion to `void*`.
The destination in `::new (&x) X(args)` must name a mutable automatic
object of exactly class `X` in `main` or an eligible local `X&`. As for
`int&`, the reader follows reference chains and checks both arms of a
conditional lvalue. In `X& r = choose ? x : y;`, both names must lead
to complete eligible objects of type `X`. The condition runs once, at
binding. Later `r.~X()` and `::new (&r) X(args)` keep the declaration ID
of `r` and use the selected object's storage and scope-exit registration.

Only parentheses may intervene between the operation and the name.
A conditional directly under `&`, a pointer dereference, a temporary,
a base or member subobject, an array element or a handler binding cannot
supply a target, even through another reference.

Replacing a complete object also replaces its ordinary class members.
For example, if `x` owns `m` and `m` owns `d`, a pointer to `x.m.d`
can designate the corresponding member after successful construction.
The reader follows fields held by value, checking each distinct class
once. Each level can contain scalars, pointers, references to scalars
and further class members. Bases, virtual functions, arrays, unions,
references to classes, cv-qualified field types and
`[[no_unique_address]]` are excluded at every level. The check uses
both the written and desugared field type before qualification erasure.
It does not follow pointer or reference targets. Rebinding a reference
member leaves its original referent's lifetime unchanged.

`Expr.placeClass` retains the declaration ID, class name and a direct
`Expr.construct` for the complete object. The constructor keeps argument
conversions, side effects and braced sequencing. Even bare `X` has a
constructor child. Clang's zero-initialization flag distinguishes it
from `X()` when value-initialization requires preliminary zeroing.
Aggregate placement and constructors that require default arguments
are outside this subset.

An explicit `x.~X()` needs no header. Clang represents it as a member
call even for an implicit destructor. The reader checks the selected
destructor ID and the same local and reference restrictions, then emits
`Expr.endClass`. Both lifetime operations count as writes in the
unsequenced-access check. A trivial defaulted destructor creates no
scope-exit obligation even when Clang supplies its body. After an
explicit call to an empty user-provided destructor, the program still
needs a [live replacement at scope exit](../tests/class_owed.cpp).

An implicit or defaulted destructor is also nontrivial when any owned
member has a nontrivial destructor. The reader checks
`definitionData.dtor.nonTrivial` and retains the selected destructor's
mangled name and exception specification. When a used defaulted
declaration has no body in the dump, the reader supplies its empty body.
The machine separately destroys completed members in reverse order.
This keeps the owner's scope-exit obligation and allows a throwing
member destructor to propagate through an implicit `noexcept(false)`
destructor. See N4861
[[basic.life]](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8),
[[class.dtor]](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#8),
[[except.spec]](https://timsong-cpp.github.io/cppwp/n4861/except.spec) and
[[expr.new]](https://timsong-cpp.github.io/cppwp/n4861/expr.new).

For a list-initialized local `std::array<int, N>` with positive `N`, the
reader checks that Clang's nested storage initializer has type `int[N]`.
The elements use ordinary array storage. A separate subscript expression
checks the library precondition even for a discarded glvalue. A range
loop over a named local keeps the user's variable ID and whether the
binding copies or aliases each element. The machine traverses the range
in order. It does not execute the implementation's iterator functions.
See N4861 [[array.overview]](https://timsong-cpp.github.io/cppwp/n4861/array.overview),
[[array.access]](https://timsong-cpp.github.io/cppwp/n4861/array.access)
and [[stmt.ranged]](https://timsong-cpp.github.io/cppwp/n4861/stmt.ranged).

The thread fragment recognizes a bounded publication example. Two
distinct `int` locals and a `std::atomic<int>` flag start at zero.
The writer assigns a literal payload and stores one with release or
relaxed ordering. The reader loads once with acquire or relaxed ordering
and copies the payload to the result only on a nonzero load. Both thread
lambdas must capture exactly their shared variables by reference. The
caller starts and joins the writer and reader in that order. The reader
matches declaration IDs for every capture, assignment, atomic receiver
and join. It rejects extra worker effects, a miss branch, and later uses of
the flag or thread handles. The two ordinary locals remain visible after
the region. The machine assumes successful thread creation and joins.

A load of the released value with acquire ordering synchronizes the data
accesses. A relaxed operation on either side removes that guarantee. The
race diagnosis applies to the execution in which the reader observes the
store and accesses the payload. See N4861
[[atomics.order]](https://timsong-cpp.github.io/cppwp/n4861/atomics.order),
[[intro.races]](https://timsong-cpp.github.io/cppwp/n4861/intro.races)
and [[thread.thread.member]](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.member).

## Frontend limits

Clang checks `const` access before the reader erases qualifiers. A pointer
field read through a const owner can have type `T *const`. Copying this
pointer or binding `T *const&` preserves access to the original pointee.
The type `const T *` also restricts access to that pointee. The reader
checks the original Clang types when rejecting casts that can discard
const or convert a pointer to const into an integer token. This includes
the implicit derived-to-base step of a C-style cast, where Clang can
already have removed the qualifier before the outer cast. See N4861
[[expr.ref]](https://timsong-cpp.github.io/cppwp/n4861/expr.ref),
[[dcl.type.cv]](https://timsong-cpp.github.io/cppwp/n4861/dcl.type.cv)
and [[expr.cast]](https://timsong-cpp.github.io/cppwp/n4861/expr.cast).

Volatile types, unrestricted inclusion of other files and promoted compound assignments are
outside the current fragment. Other exclusions include class-valued
parameters and results by value, general placement allocation,
delegating constructors and out-of-class method definitions. Clang checks
`override` and `final`. The frontend rejects unsupported declaration attributes,
including custom alignment, packed records,
`[[no_unique_address]]` and Clang's implicit `MaxFieldAlignmentAttr` from
`#pragma pack`. An implicit attribute without its own position is diagnosed
at the declaration. To avoid inventing an evaluation order for
undefined behavior, the frontend rejects potentially conflicting reads and
writes across unsequenced arithmetic or comparison operands. This coarse
check can also reject independent objects. It does not treat argument
expressions of a direct call as unsequenced with each other. See N4861
[[intro.execution]](https://timsong-cpp.github.io/cppwp/n4861/intro.execution)
and [[expr.ass]](https://timsong-cpp.github.io/cppwp/n4861/expr.ass).
Translation bounds statement and expression nesting independently at 512,
and type nesting at 32. These bounds are separate from interpreter fuel.
