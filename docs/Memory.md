# Object storage and lifetime decisions

## Which runtime identities should an address distinguish?

[Ramananandro, Dos Reis and Leroy, POPL 2012, §§3.2–3.3](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf)
distinguish complete objects, their subobjects and the progress of construction.
The Lean model uses fresh allocation identities with an element index, reserving
identity zero for null. A record owns a separate allocation for each scalar
member. A reference, including a reference member, borrows the original location.
An array uses a single allocation with independently addressable elements. This
allows two instances of the same class to share a field declaration ID while
their members remain distinct. It also keeps pointer arithmetic within a single
array. An optional owner and byte offset support comparisons of sibling
members without allowing a pointer to walk across member boundaries.

The comparison point is C++20 working draft **N4861**,
[`[basic.life]`](https://timsong-cpp.github.io/cppwp/n4861/basic.life),
[`[dcl.ref]`](https://timsong-cpp.github.io/cppwp/n4861/dcl.ref) and
[`[expr.add]`](https://timsong-cpp.github.io/cppwp/n4861/expr.add).
A scalar has extent one. Array arithmetic permits the one-past position,
including a zero-length dynamic array's initial pointer. Dereference and
reference binding require a live element. The null-plus-zero and null-minus-null
exceptions are explicit. Separate storage identities cannot be subtracted.
The model chooses unequal when comparing a complete object's start address
to the one-past address of a different complete object. The relation can also
allow equality under [`[expr.eq]`](https://timsong-cpp.github.io/cppwp/n4861/expr.eq)/3.1.
An array element is a subobject, but its first element represents the array's
start address. See [`[basic.compound]`](https://timsong-cpp.github.io/cppwp/n4861/basic.compound),
[`[intro.object]`](https://timsong-cpp.github.io/cppwp/n4861/intro.object) and
the wording discussion in [CWG 2786](https://cplusplus.github.io/CWG/issues/2786.html).
The choice predicate covers distinct, live, nonempty complete storage blocks.
For direct scalar members, lay out fields in declaration order, rounding each
start to its natural alignment. Both size and alignment are 1 for bool, 4 for
int and unsigned int, and 8 for long, unsigned long, pointers and reference
slots. Equality and ordering within one record use these offsets. See
[the ABI layout rule](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#class-types)
and [D7](../DISAGREEMENTS.md#d7--adjacent-scalar-members). No complete
byte-level object representation is exposed. Non-default alignment, unions,
bit-fields and overlapping fields are outside this model.

## When does access stop being valid?

Automatic allocations belong to a lexical scope. A scope exit retires them,
leaving tombstones so that recycled variable names and recursive calls cannot
revive old pointers. Heap objects survive scope exit. Deleting null has no
effect. A non-null delete must address the beginning of live dynamic storage
and match the scalar or array form. A successful single-record new-expression
transfers the construction result and destructor registration from its temporary
scope to the heap without changing object or member identity. Single-object
delete checks the allocation before running the destructor and retires the
record and its owned members afterward. A record whose destructor has
started rejects a second delete even while its member storage remains live. Reference members still refer to their
original objects. Arrays of records are unsupported. Allocation models successful
allocation within the documented limits. Allocation failure, exceptions, custom allocators,
placement new and storage reuse are outside the model.

These choices follow N4861
[`[basic.stc]`](https://timsong-cpp.github.io/cppwp/n4861/basic.stc),
[`[basic.indet]`](https://timsong-cpp.github.io/cppwp/n4861/basic.indet) and
[`[expr.delete]`](https://timsong-cpp.github.io/cppwp/n4861/expr.delete).
Indeterminate scalar contents remain distinct from zero. Reading one is UB
for the scalar types supported here. Copying a stale pointer retains its
identity. Dereferencing or deleting it is diagnosed as UB.

## How are member construction and destruction ordered?

The [object-model study](https://gallium.inria.fr/~tramanan/cxx/) motivates
keeping object storage, initialized contents and pending cleanup separate.
For scalar and reference members, the store reserves slots in declaration
order. A reference slot has no referent until initialization. Memberwise copy
or move reuses reference bindings and copies the values of scalar members.
Constructor and destructor bodies execute in the control machine. Its
successful construction path registers a destructor in the scope. Scope
actions run newest first, with member storage available during the destructor
body and retired afterward. Moving ownership of a temporary into the enclosing
scope preserves its identity and moves the cleanup action with it.

The C++20 checks are N4861
[`[class.base.init]`](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[`[class.dtor]`](https://timsong-cpp.github.io/cppwp/n4861/class.dtor),
[`[class.temporary]`](https://timsong-cpp.github.io/cppwp/n4861/class.temporary)
and [`[stmt.return]`](https://timsong-cpp.github.io/cppwp/n4861/stmt.return).
The lifetime and storage of a class object are distinct. Its lifetime ends
when its destructor starts. Access during the body is governed by
[`[class.cdtor]`](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor).
The current scalar-member model does not implement the general C++ construction
phase rules. Nested record and array members, multiple inheritance and virtual
dispatch need separate extensions. In particular, repeated non-virtual bases
need distinct identities, a shared virtual base needs one identity in the most
derived object, and a virtual call during construction or destruction needs
the active constructor's or destructor's final overrider.

## How does a wide integer preserve a pointer?

N4861 [`[expr.reinterpret.cast]`](https://timsong-cpp.github.io/cppwp/n4861/expr.reinterpret.cast)
requires a round trip to the same pointer type through a sufficiently wide
integer. The implementation-defined numeric token is `2^32 * block + index`.
The model limits both the allocation number to less than `2^31` and the
element count to less than `2^32`, so the token fits a signed LP64 long,
even one past the array. Larger allocations are unsupported. Null maps to
zero. The inverse validates the allocation, index and requested pointee type.
These numbers represent abstract addresses and have no promised relationship
to native byte addresses. The frontend conservatively rejects casts of
pointers to const into integers because the runtime type tags erase cv
qualification.

## Local checks

Run `lake build Theseus.Memory` and `lake env lean tests/memory.lean`.
The latter checks 58 concrete cases and prints the axioms of these theorems.

| Theorem | Guarantee |
| --- | --- |
| `Memory.reference_alias` | A successful reference binding leaves all blocks unchanged and lookup recovers the same location. |
| `Memory.load_write` | A successful write of an initialized value can be read back at that location. |
| `Memory.pointer_roundtrip` | After a successful pointer-to-integer conversion, decoding in the same memory recovers the pointer. |
| `Memory.pointer_roundtrip_as` | The same result holds with a compatible target pointee type. |
| `Memory.unspecifiedEq_symm` | The test for unspecified pointer equality is independent of operand order. |

These proofs concern the Lean operations. They assume the caller supplies the
right types, initialization mode and scope boundaries. They do not prove
that Clang translation always satisfies those conditions.
