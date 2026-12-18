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
