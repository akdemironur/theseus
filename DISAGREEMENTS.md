# Differential investigation log

The target is C++20 on x86-64 Linux, LP64. These records use
[public draft N4861](https://isocpp.org/files/papers/N4861.pdf).
The native runs used GCC 15.2.0 (Ubuntu 15.2.0-16ubuntu1) and Clang 22.1.2
(Ubuntu 1ubuntu1), each with `-std=c++20` at `-O0` and `-O2`.
The CLI uses Lean 4.37.1 and the Rust harness pins Ephyra 0.0.1.

## D1 · GCC passes the final counter value twice

The original source returned `a * 10 + b` from a two-argument function called
with `++i, ++i`. At `i = 0` the permitted results are 12 and 21. GCC produced 22
at both levels. Clang produced 12 at both levels and Theseus produced 12.
A smaller test eliminates the decimal encoding and the choice of evaluation order.

```cpp
int f(int a, int b) { return a == b; }
int main() { int i = 0; return f(++i, ++i); }
```

| Reduced case | GCC -O0 | GCC -O2 | Clang -O0 | Clang -O2 | Theseus | Required |
| --- | --- | --- | --- | --- | --- | --- |
| Equality of the parameters | 1 | 1 | 0 | 0 | 0 | 0 |

### Why this points to GCC

This is consistent with
[GCC PR c++/78734](https://gcc.gnu.org/pipermail/gcc-bugs/2016-December/567220.html).
Under N4861 §7.6.1.2 [expr.call]/8, parameter initializations, including their
value computations and side effects, are indeterminately sequenced. One
initialization completes before the other [intro.execution]. Each prefix
increment produces an lvalue [expr.pre.incr]. Initializing the corresponding
`int` parameter reads the new value [conv.lval]. The two values must differ.
Clang's `-Wunsequenced` warning does not change this C++20 rule.

### Independent checks

The reduced source reproduces outside the Rust driver. No headers,
undefined inputs or address-dependent values are involved. The Clang AST
includes a separate `LValueToRValue` above each increment. GCC's `-O0` GIMPLE
dump increments `i` twice before calling `f(i, i)`. To inspect both from the
repository root, run

```sh
src="$PWD/fuzz/tests/differential/argument.cpp"
clang++-22 -std=c++20 -fsyntax-only -Xclang -ast-dump "$src"
out=$(mktemp -d)
g++ -std=c++20 -O0 -fdump-tree-gimple="$out/dump" -c "$src" -o "$out/case.o"
cat "$out/dump"
```

### Regression policy

Keep the C++20 oracle and the [minimized regression](fuzz/tests/differential/argument.cpp).
Run the two strict checks explicitly. They are expected to fail with this GCC.
At seed 20261218, iteration zero, Ephyra shrank the initial counter from 1
to 0 in one step.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_pr78734 -- --ignored --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_pr78734 -- --ignored --exact --nocapture
```

The remaining question is which GCC releases produce the expected result.
The project makes no claim about other releases.

## D2 · Two allowed argument orders

```cpp
int f(int a, int b) { return a * 10 + b; }
int main() { int i = 0; return f(i++, i++); }
```

GCC returned 10 at both optimization levels. Clang returned 1 at both. Theseus returned 1.
This is a **permitted difference**. N4861 [expr.post.incr] yields the previous
value and [expr.call]/8 allows either complete parameter initialization to
happen first. The allowed set is exactly `{1, 10}`. The harness independently
checks each result against this set shifted by 11 times the generated starting
counter. A compiler majority cannot invalidate a legal choice. There is no
open semantic question for this example.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential argument_order -- --exact --nocapture
```

## D3 · Comparing a one-past pointer with another object's address

```cpp
int main() { int x = 0; int y = 0; return &x + 1 == &y; }
```

The `combinations` property exercised this comparison and its negation at
seed 20261218. Reducing both initializers to zero preserved the difference.
GCC returned 1 at `-O0` and 0 at `-O2`. Clang returned 0 at both levels and
Theseus returned 0. This is a **permitted difference** under N4861
[[expr.eq]/3.1](https://timsong-cpp.github.io/cppwp/n4861/expr.eq#3.1) and
[basic.compound]. Each scalar is treated as a singleton array for pointer
arithmetic. The comparison spans two distinct complete objects, one operand
being one past the end. Both 0 and 1 are allowed independently in each run.
No address or address-derived integer is compared across executions. There
is no open semantic question for this example.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential combinations -- --exact --nocapture
```

## Interrupted build during a supplementary run

At seed 8731209 the `assignments` and `scalars` properties at iteration 82,
and `objects` and `pointers` at iteration 83, reported status 127 and empty
CLI output while Lake was replacing the binary. The launcher reported a missing
executable. All four native results agreed with the oracle in each case.
Even an assignment trace simplified to an empty sequence with initial value
zero showed the launch error. All four stored inputs and 384 fresh draws
passed after pinning the executable for the run. This was an environment
failure before evaluation. The harness continues to fail on missing executables.
See [the testing instructions](fuzz/README.md) for concurrent build isolation.

## D4 · Trivially destructible temporary

Handcrafted diagnostic probe, no generator seed. Lean 4.37.1 with Ubuntu Clang
22.1.2 as the elaborator. The flags were `-x c++ --target=x86_64-pc-linux-gnu
-std=c++20 -pedantic-errors -fsyntax-only -fno-color-diagnostics -Xclang
-ast-dump=json`. No native execution was used as an oracle.

```cpp
struct A { int x; A(A*& p) : x(42) { p = this; } };
int main() { A* p = nullptr; A{p}; return p->x; }
```

Before the fix the CLI returned `ok 42`. The first regression in
`temporaryBoundaries` in `tests/frontend.lean` reproduced the failure before
the translator changed. Clang emitted a bare `CXXTemporaryObjectExpr`. Its
trivial destructor needs no generated code, yet the lifetime ends at the
semicolon following `A{p}`. The translator now synthesizes the missing
full-expression boundary. The CLI reports `ub … object outside its lifetime`.
The test also checks conditions, scalar temporaries and a call that uses the
temporary while alive. Classification is a fixed frontend bug. No open
question remains for this case. See C++20 draft N4861
[[class.temporary]](https://timsong-cpp.github.io/cppwp/n4861/class.temporary)
and [[basic.life]](https://timsong-cpp.github.io/cppwp/n4861/basic.life).
## Memory and frontend diagnostics

These were hand-written, minimized probes with no generator seed. They use
Lean 4.37.1 and Clang 22.1.2 for `-std=c++20 -fsyntax-only` elaboration on
x86-64 Linux. No native result was used as an oracle for either UB case.

### D5 · Scope exit and an older destructor

```cpp
struct S { int* p; ~S() { ++*p; } };
int main() { S s{nullptr}; int x = 0; s.p = &x; }
```

Before the fix, the CLI reported `ok 0`. Its scope exit kept every scalar alive
until all destructor bodies finished. The Clang tree and typed AST already
preserved declaration order. The ordering error was in the Lean cleanup queue.
N4861 [`[stmt.jump]`](https://timsong-cpp.github.io/cppwp/n4861/stmt.jump)/2
and `[basic.life]` require the later scalar to be destroyed first. The failing
Lean guard checked this order before the queue was changed. Interleaving
retirement actions now gives `ub ... object outside its lifetime` on
[`tests/memory_destroy_order.cpp`](tests/memory_destroy_order.cpp). The
ordering question is resolved for supported automatic storage.

### D6 · Modification of const storage via an integer

```cpp
int main() {
    const int x = 1;
    *reinterpret_cast<int*>(reinterpret_cast<long>(&x)) = 2;
    return x;
}
```

Before the fix, the CLI reported `ok 2`. The Clang cast operand was a pointer
to const, but the translated type omitted that qualifier. Modifying the
underlying const object is UB under N4861
[`[dcl.type.cv]`](https://timsong-cpp.github.io/cppwp/n4861/dcl.type.cv)/4.
The failing [`tests/memory_const_token.cpp`](tests/memory_const_token.cpp)
now receives `unsupported ... integer token for pointer to const`. This is a
frontend restriction. A future model of cv-qualified storage could permit
read-only round trips and diagnose the write itself.

## D7 · Adjacent scalar members

```cpp
struct S { int a, b; };
int main() { S s{}; return &s.a + 1 == &s.b; }
```

Both native compilers returned 1 at both optimization levels. Theseus produced
0 before the fix and 1 afterward. This hand-reduced case is saved in
[tests/member_layout.cpp](tests/member_layout.cpp). The generated property
`member_layout` at seed 20261218, iteration 0, shrank the comparison mask
from 13 to 0. Its test program returns the index of the first failed check,
so the old interpreter produced 1 where both compilers produced 0.

The standalone CLI check failed before the fix. The expressions in the
Clang AST named the right fields and retained both address operations.
`clang++-22 -std=c++20 -fsyntax-only -Xclang -fdump-record-layouts tests/member_layout.cpp`
showed offsets 0 and 4. N4861 [expr.eq]/3, [basic.compound] and [class.mem]
distinguish represented address from the identity of a subobject. Both fields
belong to the same complete object, so D3's permission does not apply.

This was a memory model bug. Store each scalar member's owner and natural
LP64 offset for comparison. Keep its original identity for dereference and
subtraction. The suite checks that accessing the second field via the
one-past pointer to the first still diagnoses UB. Comparisons for packed,
overlapping and inherited members remain outside the supported layout.

```sh
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential member_layout -- --exact --nocapture
```

## D8 · Recursive deletion during destruction

```cpp
struct S { int x = 1; ~S() { if (x) { x = 0; delete this; } } };
int main() { delete new S; }
```

A hand-written UB probe with no seed exposed a second entry into the
destructor. The translated body retained the nested delete. With Clang 22.1.2
and the same elaboration flags as D4, the original CLI returned `ok 0`.
[The failing regression](tests/repeated_destruction.cpp) preceded the fix.
No native UB result was collected. Under N4861 [class.dtor], [class.cdtor]
and [basic.life], a destructor can still use the object's members, but
invoking destruction again is undefined. The store now marks the object as
under destruction before entering its body. The CLI reports
`ub … destructor already running`. This fixes the modeled case. Explicit
destructor calls, storage reuse and placement construction remain excluded.

## D9 · A reference was bound after its argument temporary had expired

```cpp
const int& id(const int& x) { return x; }
int main() { const int& r = id(42); return 0; }
```

This was a hand-written lifetime probe. All four native builds returned 0,
and Theseus reported an expired object at the declaration of `r`. The
[CLI regression](tests/indirect_reference.cpp) failed before the change.
Clang emitted an `ExprWithCleanups` around the call with a materialized
integer argument, which the translator retained. The old machine put
cleanup before the binding. In N4861
[intro.execution](https://timsong-cpp.github.io/cppwp/n4861/intro.execution),
initialization itself belongs to the full-expression.
[class.temporary](https://timsong-cpp.github.io/cppwp/n4861/class.temporary)
keeps the argument alive through that full-expression. Returning a reference
through `id` does not extend the argument's lifetime further.

This was a control-flow bug. The new `bindOuter` rule completes initialization
in the destination scope before the temporary scope exits. The minimized
program now returns 0. The `indirect_reference` property passed eight draws
at seed 20261218. A separate Lean-only probe reads `r` in the next statement
and reports UB. No open question remains for this binding pattern.

## D10 · Address of an array element

```cpp
#include <array>
int main() { std::array<int,1> a{}; return *&a[0]; }
```

The `standard_arrays` property failed at seed 20261218, iteration 0.
The original tuple `(0,55,0,false)` shrank to `(0,0,0,false)`. The four
native builds returned 1 on the shrunk property and 0 on the further
[reduction](tests/array_alias.cpp). Theseus rejected the unary operator
in both. The flags and versions at the top apply. The offending glvalue
was already an `int`. Clang serialized the address as `value_type *`.
The failed property, original CLI replay and minimized test establish a
frontend gap. The translator resolves the alias for this checked standard
array access before taking the address. This preserves the element identity
required by [array.overview](https://timsong-cpp.github.io/cppwp/n4861/array.overview)
and [expr.unary.op](https://timsong-cpp.github.io/cppwp/n4861/expr.unary.op).
The reduced CLI case now returns 0 and the property replay passes.
No general library alias resolution is assumed.

```sh
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential standard_arrays -- --exact --nocapture
```

## D11 · A throwing destructor canceled a jump

```cpp
struct X { ~X() noexcept(false) { throw 42; } };
int main() { try { X x; return 1; } catch (int n) { return n; } }
```

A hand-written probe and [the saved failing case](tests/throwing_exit.cpp)
returned 42 on all four native builds. Theseus reported `terminate no
matching handler`. The generated `throwing_destructors` case at seed
20261218, iteration 1, shrank from `(21,true)` to `(2,true)`. Both
compilers returned 2 at both optimization levels and the old interpreter
again terminated. The header gives the compiler versions and flags.

The AST retained the try block, non-throwing specification set to false,
and throw. The trace showed the destructor running after its handler was
removed. Under [stmt.jump](https://timsong-cpp.github.io/cppwp/n4861/stmt.jump),
[stmt.return](https://timsong-cpp.github.io/cppwp/n4861/stmt.return) and
[except.throw](https://timsong-cpp.github.io/cppwp/n4861/except.throw), the
scope exit can still transfer control to that handler. This was a control
bug. A jump now pauses at each cleanup with its original continuation
intact. Only successful cleanup resumes the jump. The saved case, replays
at iterations 0 and 1, break, continue, and fallthrough from a handler now
pass. An exception escaping cleanup during exception propagation remains
a distinct termination case. No question remains for the reduced example.

```sh
EPHYRA_REPLAY=20261218:1 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential throwing_destructors -- --exact --nocapture
```

## D12 · A reader can miss the release store

The minimal [message-passing example](examples/publication.cpp) uses two
ordinary integers initialized to zero and one atomic flag initialized to
zero. The writer assigns 42 to the payload and stores one with release
ordering. The reader copies the payload if an acquire load sees one.
The programs use the versions and flags above with `-pthread`. In one
hand-run sample with no random seed, GCC returned 42 at both levels and
Clang returned 42 at `-O0` and 0 at `-O2`. Theseus chose 42. Runs can
differ with the same binary. The harness also observed both schedules.

The two joins precede the final read. Neither join orders the atomic load
after the store. Both 0 and 42 are permitted under
[intro.races](https://timsong-cpp.github.io/cppwp/n4861/intro.races) and
[atomics.order](https://timsong-cpp.github.io/cppwp/n4861/atomics.order).
The [event proofs](docs/Concurrency.md) account for the two sources of
the flag value. This is a permitted difference, with no semantic change
required. The `publication` generator checks set membership for each run.
Cases that can race are excluded from native execution.

## D13 · Local functions with the same name in two units

[Interface](tests/module_linkage/m.cppm) and [importer](tests/module_linkage/main.cpp)
for the minimized handwritten case follow.

```cpp
// m.cppm
export module m;
static int inside() { return 42; }
export int seen() { return inside(); }

// main.cpp
import m;
static int inside() { return 1; }
int main() { return seen(); }
```

All four builds returned 42. Theseus returned 1. The generated
`module_internal_linkage` property at seed 20261218, iteration 0, shrank to
`(0,0,0,false)`, giving native 16 and Lean 1. D13–D15 use the versions at
the top and the [module build commands](fuzz/README.md#module-builds)
with GCC `-fmodules-ts` and Clang `--precompile` and `-fmodule-file`, at
both `-O0` and `-O2`.

The original dumps had distinct declaration IDs but the same mangled
name `_ZL6insidev`. The machine looked up the first body with that name.
[basic.link](https://timsong-cpp.github.io/cppwp/n4861/basic.link) gives each
static function internal linkage. The body of the exported non-inline function
may use its unit's internal function. This was a frontend identity bug.
[The regression](tests/cli.py) failed before the fix. The module now has
a private symbol namespace. Imported references resolve the exported
declaration's identity and hence its symbol. The minimized test returns 42
and the generated replay passes. General multi-unit linking remains excluded.

## D14 · Imported name in an array initializer

```cpp
// m.cppm
export module m;
export int x = 42;

// main.cpp
import m;
int main() { int a[2] = {x}; return a[0]; }
```

The [two-file regression](tests/module_array) returned 42 on all four
native builds. Theseus reported no active declaration for an importer id.
With seed 20261218 and `module_internal_linkage` iteration 2, Ephyra shrank
`(3,12,8,false)` to `(3,0,0,false)`. All four native builds returned 0 and
the same Lean diagnostic occurred. Explicitly initializing both elements
removed the failure.

Clang put the reference to the exported variable under `array_filler`,
a sibling of `inner`. The module linker visited only `inner` while the array
reader visited both. The reduced CLI regression failed before the linker
was corrected. It now resolves references on both paths. The original
program and the replay pass. This is a translation bug under
[module.import](https://timsong-cpp.github.io/cppwp/n4861/module.import) and
[dcl.init.aggr](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr).
No question remains for these initializer forms.

```sh
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential module_internal_linkage -- --exact --nocapture
EPHYRA_REPLAY=20261218:2 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential module_internal_linkage -- --exact --nocapture
```

## D15 · Clang emits the other unit's private function body

```cpp
// counter.cppm
export module counter;
static int inside() { return 2; }
export int seen() { return inside(); }

// main.cpp
import counter;
static int inside() { return 1; }
int main() { seen(); return inside(); }
```

The original variant of `module_internal_linkage` evaluated
`seen() + 2 * inside()`. Ephyra seed 20261218, iteration 5, shrank
`(3,4,7,true)` to `(0,0,0,true)`. With 16 in the interface and 1 in the
importer, Theseus and GCC returned 18, while Clang returned 48.
[The reduced test](fuzz/tests/differential/clang_modules) removes arithmetic.
Theseus and GCC returned 1. Clang 22.1.2 returned 2 at both levels.
Removing the call to `seen()` restored 1.

The importer's Clang AST identifies its own definition returning 1.
The importer's LLVM IR instead defines the internal function to return
2 before the linker runs. At `-O2`, Clang folds the result to 2.
The same failure occurs with separate compilation. From a scratch copy
of the reduced files the commands are

```sh
opt=-O0  # repeat at -O2
clang++-22 -std=c++20 "$opt" --precompile counter.cppm -o counter.pcm
clang++-22 -std=c++20 "$opt" -c counter.pcm -o module.o
clang++-22 -std=c++20 "$opt" -fmodule-file=counter=counter.pcm -c main.cpp -o main.o
clang++-22 "$opt" main.o module.o -o separate
clang++-22 -std=c++20 "$opt" -fmodule-file=counter=counter.pcm -S -emit-llvm main.cpp -o main.ll
```

The internal linkage rule from D13 requires 1. This appears to be a Clang
code-generation defect. Its status in other releases is unknown. Keep the
oracle at 1 and run the expected failure separately. The passing corpus
still exercises module-local names with the exported wrapper. It excludes
this exact two-body emission pattern.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential clang_module_linkage -- --ignored --exact --nocapture
```

## D16 · A const source object qualifies its pointer field

A large-array copy test first exposed this translation gap. The reduced
case removes the array and keeps the read through a const reference.

```cpp
struct T { int n; };
struct I {
    T* p;
    I(T& t) : p(&t) {}
    I(const I& o) : p(o.p) { ++p->n; }
};
int main() { T t{41}; I x(t); I y(x); return t.n; }
```

In `large_array_copies`, seed 20261218 at iteration 2 shrank
`(4,12,8,false)` to `(4,0,0,false)`. The 33-element copy throws on
element 32. All four native executions returned 32 and the CLI rejected
the read of `int *const`. The same parser gap arose at iterations 3 and
14. With the smaller program above, GCC and Clang each returned 42 at
both levels. The CLI rejected `T *const` before execution.

Clang correctly qualifies the pointer field when read through `o`.
The target of the pointer is still mutable per
[[expr.ref]](https://timsong-cpp.github.io/cppwp/n4861/expr.ref) and
[[dcl.type.cv]](https://timsong-cpp.github.io/cppwp/n4861/dcl.type.cv).
The frontend now recognizes the top-level `*const` spelling, including
under references. Volatile access stays excluded. The reduced case
returns 42. All three stored inputs, the original replay and a fresh
64-draw run passed. The harness and the expected answers are unchanged.

## D17 · A base conversion inside a C-style cast can remove const

```cpp
struct B { int n; };
struct D : B {};
int main() { const D d{{1}}; ((B*)&d)->n = 2; return d.n; }
```

A directed review of D16 found this separate frontend error. There was no
random seed. Both compilers accepted the source with `-std=c++20 -fsyntax-only`.
No native binary was executed. The CLI incorrectly reported `ok 2`.
Clang's implicit `DerivedToBase` conversion already produces `B*` from
`const D*`. Checking just the outer no-op cast missed that change.

The write to the const object has undefined behavior under
[[dcl.type.cv]/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.type.cv#4).
See also [[expr.cast]](https://timsong-cpp.github.io/cppwp/n4861/expr.cast)
and [[conv.ptr]](https://timsong-cpp.github.io/cppwp/n4861/conv.ptr).
Until the store distinguishes const objects, the frontend conservatively
rejects such a conversion with a location. A cast alone does not imply a
write to a const object. The regression checks rejection at the conversion.

## D18 · A cleanup wrapper hid the result object

```cpp
struct R { int x; R() { x += 42; } ~R() {} };
struct O { R r = R(); };
int main() { O o = O(); return o.r.x; }
```

This directed case and its `R r[1]{R()}` variant have no random seed.
The four native builds returned 42. The first implementation of recursive
zero-initialization reported a read of an indeterminate value. Clang's
`CXXBindTemporaryExpr` inserted a marker between construction and the
destination. The same issue affected a comma expression's right operand.

Under [[dcl.init]/6,8,17.6.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.1)
the initial zero belongs to the final subobject. A same-type prvalue
initializes that subobject directly. The machine now follows these
transparent wrappers when finding the destination and still executes
their continuations. An independent temporary or constructor local does
not inherit the zero. [The reduced case](tests/zero_init_elision.cpp)
and both generated forms now pass.

## D19 · The only initializer is a prvalue of the aggregate's own type

```cpp
struct R { int x; };
int main() { R r{R{42}}; return r.x; }
```

Directed reduction of [a nested member](tests/zero_init_list.cpp), without
a seed. Both compilers returned 42 at both levels. The CLI instead reported
`main must return an integer`. It treated the inner aggregate object as
the value of the first scalar field.

For an aggregate target, [[dcl.init.list]/3.2](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#3.2)
directs initialization from the single element. Translation now forwards
the same-class prvalue to its destination. The reduced source, nested
member and heap cases pass. The related non-aggregate spelling without
a selected constructor has a separate located diagnostic because of
[CWG 2311](https://cplusplus.github.io/CWG/issues/2311.html). Clang's
explicitly selected copy and move constructors retain their normal path.

## D20 · GCC discards a required zero before an element constructor

```cpp
struct R { int v; int& alias; R() : alias(v) {} };
struct O { R r[2]; };
int main() { O x = O(); return x.r[0].alias; }
```

The original `recursive_zero_initialization` run at seed 20261218,
iteration 43, shrank `(6,35,0,false)` to `(6,0,0,false)`. The shrunk
source adds zero through the references and returns the two integers'
sum. Theseus, GCC at `-O0` and Clang at both levels returned zero.
GCC 15.2 at `-O2` returned 24 in the harness. On other invocations the
same erroneous stack load can return zero by chance.

The smaller source above removes both additions. GCC's initial GIMPLE
contains a zero store before construction. Optimized GIMPLE marks the
storage clobbered at the beginning of the inlined constructor, then
reads the integer without that store. The [strict fixture](fuzz/tests/differential/zero_lifetime.cpp)
first writes 24 to a separate array in an earlier scope. Its lifetime ends
before `x` is initialized. This makes the discrepancy repeatable on the test
machine. GCC at `-O2` returned 24, the other three native builds and
Theseus returned zero. Inspect it with

```sh
g++ -std=c++20 -O2 -Wall -fdump-tree-original -fdump-tree-optimized \
    fuzz/tests/differential/zero_lifetime.cpp -o /tmp/theseus-zero
/tmp/theseus-zero
echo "$?"
```

The default constructor of `O` is implicit. Its value-initialization first
zero-initializes both `R::v` members. The reference gets no preliminary
value and then binds to its own element's integer. Default-initializing
the scalar does not overwrite its zero. See N4861
[[dcl.init]/6–8](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#6),
[[class.base.init]/9](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#9)
and [[dcl.ref]](https://timsong-cpp.github.io/cppwp/n4861/dcl.ref).

This appears to be a GCC lifetime optimization defect. Its status on
other versions is unknown. The [GCC option description](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/gcc/Optimize-Options.html#index-flifetime-dse)
explains why changing lifetime-based dead-store elimination affects
pre-constructor writes. Either `-flifetime-dse=1` or `-fno-lifetime-dse`
restores zero here. Only the GCC `-O2` comparison in this one passing
property adds `-fno-lifetime-dse`. Both strict tests keep the original
flags and the same expected values. The campaign reuses the original
seed, input domain and shrinking. The reduced fixture is independent
of the random sequence.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_zero_lifetime -- --ignored --nocapture --test-threads=1
EPHYRA_REPLAY=20261218:43 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential recursive_zero_initialization -- --exact --nocapture
```

## D21 · GCC repeats destruction of a completed local row

[Reduced source](tests/standalone_unwind.cpp) for the C++20 flags and
versions above, found by a fixed size sweep and reproduced with Ephyra
seed 20261218 in `gcc_row_cleanup_campaign`.

```cpp
struct X {
    int* p;
    X(int& n, bool fail) : p(&n) { if (fail) throw 1; }
    ~X() { ++*p; }
};
int main() {
    int n = 0;
    try {
        X a[2][2]{{{n, false}, {n, false}}, {{n, false}, {n, true}}};
    } catch (...) { return n; }
    return 99;
}
```

Theseus and Clang returned 3. GCC 15.2 returned 5 at both optimization
levels. Three elements completed. The interrupted row contributes one
destructor, then the earlier row contributes two. The failing element's
destructor never starts. See N4861
[[dcl.init.aggr]/6–8](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6)
and [[except.ctor]/2–3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#2).

The generated explicit throw at iteration 2 shrank from
`(10,12,8,false)` to `(10,0,0,false)`. The omitted element's default
constructor at iteration 19 gave `(11,0,0,false)`. Both traces start
with constructor events and append completed destructors in reverse.
Theseus and Clang returned 240 and 67 respectively. GCC at `-O0`
returned 238 and 180, exactly the results of appending 2 then 1 a
second time. The GCC `-O2` binaries for those traces ended with signal 11.
The compact counter above avoids the trace calculation. A separate
two-row, one-column reduction using a global counter also gave two
destructions instead of one on GCC. The GIMPLE dump has cleanup for
the first row as well as cleanup for the completed outer prefix.

This appears to be a GCC exception cleanup defect. Other releases
remain untested. The ordinary generator tests automatic failures in the
first row and heap failures in the second. The CLI regression and both
strict checks retain the cross-row automatic case and the original
expected results. The strict generator preserves the discovery domain
of 14 shapes. Reproduce with

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_row_cleanup -- --ignored --nocapture --test-threads=1
EPHYRA_REPLAY=20261218:2 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_row_cleanup_campaign -- --ignored --exact --nocapture
EPHYRA_REPLAY=20261218:19 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_row_cleanup_campaign -- --ignored --exact --nocapture
```

## D22 · Materialization packed an array into one cell

A hand-written reference-binding probe, independent of the random seed,
reduced to

```cpp
int main() { const int (&a)[2] = {0, 42}; return a[1]; }
```

Both compilers returned 42 at both levels. Theseus reported an out-of-bounds
access. A second probe, `using A=int[3]; const int& r=A{42,1,2}[0];`,
returned a list from the first cell and failed the integer result check.
Clang's tree already retained the array extent and the lifetime-extending
declaration. The error was in the Lean storage operation.

Under N4861 [[dcl.init.list]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list),
[[conv.rval]](https://timsong-cpp.github.io/cppwp/n4861/conv.rval) and
[[class.temporary]/6](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6),
the reference keeps the complete temporary array alive. A failing frontend
regression preceded the fix. Materialization now reserves one cell per
element with a typed zero for omitted slots. Both reductions yield 42.
`Examples.arrayTemporary42` checks the first result in the kernel and
shape 14 of `standalone_arrays` varies both forms. No question remains
for these scalar temporaries.

## D23 · An inferred array bound was lost inside its initializer

The deterministic local initialization sweep exposed eight frontend
exclusions among 128 generated inputs. Shapes 8 and 11 failed when the
bound was inferred. The fixed inputs included `(8,0,0,false)` and
`(11,0,0,false)`. No random seed was involved. The smaller case reduced to

```cpp
int main(){int a[]{42,a[0]};return a[1];}
```

On the working tree based on `0bfc51a`, the new regression in
`tests/frontend.lean` first failed at column 23 with
`unsupported type 'int[]' (DeclRefExpr)`. GCC 15.2.0 and Clang 22.1.2
returned 42 at both `-O0` and `-O2` with `-std=c++20`,
`-pedantic-errors` and `-ffp-contract=off`.

Under N4861
[[basic.scope.pdecl]](https://timsong-cpp.github.io/cppwp/n4861/basic.scope.pdecl),
[[dcl.array]](https://timsong-cpp.github.io/cppwp/n4861/dcl.array) and
[[dcl.init.aggr]](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr),
the name is visible in its initializer, the two clauses determine the
bound and the second clause can read the completed first element.
Clang still labeled that early use `int[]` but supplied the completed
`int[2]` on the referenced declaration. The reader now recovers the
bound for a direct or parenthesized use of this exact declaration after
checking its ID, element type and every inner extent. Theseus returns 42
on the reduction and matches all 128 expected results. No question
remains for these direct and parenthesized uses.

The seeded campaign later generated an inferred two-dimensional bound
at `(11,45,4,false)`. That case now passes. Reproduce it with

```sh
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential local_initialization -- --exact --nocapture
```

## D24 · A write started an array element's lifetime too soon

A hand-written probe on the local initialization extension of `0bfc51a`
reduced to

```cpp
int main() {
    int a[2]{a[1] = 21, a[0]};
    return a[0] + a[1];
}
```

Before the fix, Theseus returned 42. The same happened through an
`int&` parameter and in a later row. The source has undefined behavior.
No native result was used. The tests use the tool versions above and
need no random seed. In a separate syntax-only check, Clang rejected
the same assignment in a required constant expression.

The declaration is already in scope. Under N4861
[[dcl.init.aggr]/6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6),
the second element's initialization follows the first. Its lifetime
has not begun at the assignment. Both reading and modifying count as
[access](https://timsong-cpp.github.io/cppwp/n4861/defns.access), which
[[basic.life]/1,7](https://timsong-cpp.github.io/cppwp/n4861/basic.life)
forbids at this point. In contrast, a declaration such as `int a[2];`
completes vacuous initialization and permits a first write to either cell.

This was a storage-model error. Failing checks in [the CLI suite](tests/cli.py)
preceded the fix. Scalar array initialization now tracks the completed
prefix of each row independently of its stored values. Only the
initializer can extend that prefix. Ordinary assignments and reads
through any alias check it. The reduction now gives `array element
outside its lifetime`. The kernel checks both a legal earlier read and
a premature write. No question remains for these scalar arrays.

## D25 · Taking the address of a future class element

A second hand-written probe on the same extension reduced to

```cpp
struct X { int n; };
int main() {
    X* p;
    X a[2]{{(p = &a[1], 40)}, {a[0].n + 2}};
    return p == a + 1 ? p->n : 1;
}
```

GCC and Clang with the versions above, `-std=c++20 -pedantic-errors
-ffp-contract=off` and both optimization levels returned 42. No seed
was involved. Theseus reported a lifetime violation at `&a[1]` but
accepted the equivalent `a + 1`. The same error affected addresses passed
as constructor arguments and addresses in a later row.

Under N4861 [[basic.life]/6–7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#6)
and [[expr.unary.op]](https://timsong-cpp.github.io/cppwp/n4861/expr.unary.op),
the storage may be designated before construction. No member is used
here until both elements have completed. The interpreter demanded the
class object at subscripting time. Two CLI regressions failed before the
fix. A glvalue may now name an in-bounds slot before construction.
Member access and non-static calls require the object at the time of use.
All reduced variants now return 42 and early calls are diagnosed. The
change does not model placement construction or storage reuse.
