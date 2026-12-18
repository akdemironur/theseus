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
constructing and destroying it. The supported model has no bases or virtual
calls. The C++20 checks here use N4861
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
had. For a defaulted constructor, the frontend distinguishes prior
zero-initialization of non-reference fields from plain default initialization.
Aggregate initialization passes an explicitly initialized prefix to a
synthetic constructor and evaluates defaulted trailing fields on the new
object. It rejects a later explicit element after a defaulted one. For
`new T(args)` with a class type, the constructor subtree stays inside the
allocation expression. A scalar `delete` keeps the operand type available
for destruction. Arrays of class objects and placement allocation are excluded.
See N4861 [[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[[dcl.init]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init),
[[dcl.init.aggr]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr)
and [[expr.new]](https://timsong-cpp.github.io/cppwp/n4861/expr.new).

## Frontend limits

Clang checks `const` access. The Lean types erase it, so casts that could
remove const and pointer-to-integer conversion of a pointer to const are
restricted. Volatile types, inclusion of declarations from other files,
self-referential local initializers and promoted compound assignments are
outside the current fragment. The frontend rejects declaration attributes
that appear in the AST, including custom alignment, packed records,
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
