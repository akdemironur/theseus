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

## How are class calls and cleanup boundaries recovered?

For a direct call the frontend resolves the selected declaration ID to its
mangled definition name. For object construction Clang 22 supplies the selected
signature and class, so the frontend indexes constructors by that pair. It
preserves braced sequencing and emits field initializers in declaration order,
even when written in another order. A member function receives a distinguished
`this` pointer before its explicit arguments. Aggregate initialization of scalar
and reference fields lowers to an internal field-initialization function.
[The object-model work of Ramananandro](https://gallium.inria.fr/~tramanan/cxx/)
motivates distinguishing the complete object from its members, including while
constructing and destroying it. The C++20 checks here use N4861
[[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[[class.copy.ctor]](https://timsong-cpp.github.io/cppwp/n4861/class.copy.ctor),
[[class.dtor]](https://timsong-cpp.github.io/cppwp/n4861/class.dtor) and
[[expr.call]](https://timsong-cpp.github.io/cppwp/n4861/expr.call).

The translator keeps full-expression cleanup, materialization and direct
lifetime extension separate. It accepts a direct extended reference only when
Clang identifies the owning declaration. Constructor results bound to a local
and directly extended temporaries transfer to the destination scope. A
temporary used as an ordinary argument expires after the enclosing full-expression.
The frontend can insert that boundary even when Clang omits cleanup metadata.

## How do member defaults and heap construction change initialization?

A member default runs in the context of the new object, so it can read an
earlier initialized field through `this`. The translator follows Clang's
`CXXCtorInitializer` selection, including `CXXDefaultInitExpr`. An explicit
member initializer suppresses the default and any side effects it would have
had. For a defaulted constructor of a class with scalar fields, the frontend
distinguishes prior zero-initialization from plain default initialization.
For classes with member or base subobjects, Clang's generated constructor
body supplies the selected default, copy or move constructor of each subobject.
Cases requiring a recursive zero-initialization phase are rejected.

For a nested aggregate, each explicit element initializes its destination
in list order. A separate helper evaluates the remaining default initializers
on the new object. This keeps expressions in the explicit prefix in the
caller's scope and avoids a synthetic copy of each class-valued element.
A later explicit element after a defaulted one is rejected.

For `new T(args)` with a class type, the constructor subtree stays inside
the allocation expression. For local and heap arrays of class objects,
the AST holds an explicit prefix and an optional expression evaluated
afresh for each remaining element. Clang may store that expression first
in its JSON `array_filler` list. A dynamic array size stays in the outer
`new` expression so its effects occur once. The `delete` expression keeps
the operand type and the distinction between scalar and array deletion.
See N4861 [[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[[dcl.init]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init),
[[dcl.init.aggr]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr)
and [[expr.new]](https://timsong-cpp.github.io/cppwp/n4861/expr.new).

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

A throw expression carries an `int` operand or no operand for rethrow.
A try statement preserves the source order of the handlers. A handler
can bind an `int` by value or by lvalue reference, including a const
reference, or catch all exceptions. Clang provides a declaration ID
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

## Frontend limits

Clang checks `const` access. The Lean types erase it, so casts that could
remove const and pointer-to-integer conversion of a pointer to const are
restricted. Volatile types, unrestricted inclusion of other files,
self-referential local initializers and promoted compound assignments are
outside the current fragment. Other exclusions include class-valued
parameters and results by value, member arrays, placement allocation,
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
