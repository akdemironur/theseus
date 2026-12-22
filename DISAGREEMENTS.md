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
Run the three strict checks explicitly. They are expected to fail with this GCC.
At seed 20261218, iteration zero, Ephyra shrank the initial counter from 1
to 0 in one step.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_pr78734 -- --ignored --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_pr78734 -- --ignored --exact --nocapture
```

The remaining question is which GCC releases produce the expected result.
The project makes no claim about other releases.

### Does the same discrepancy occur in placement construction?

Yes. The [constructor control](tests/class_argument_order.cpp) uses
`::new (&x) X(++i, ++i)`. N4861
[[expr.new]/22](https://timsong-cpp.github.io/cppwp/n4861/expr.new#22)
and [[dcl.init]/17.6.2.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.2.1)
call the selected constructor with those arguments. The same
[[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
rule applies. Theseus reports 12 and enumerates exactly {12, 21}.
GCC 15.2.0 returned 22 at both levels and Clang 22.1.2 returned 12.
The GCC `-O0` GIMPLE dump executes both increments before passing the
same variable for both arguments. This is another instance of the
potential GCC conformance defect in D1. With `X{++i, ++i}`,
[[dcl.init.list]/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4)
fixes left-to-right evaluation. Both compilers and the exhaustive search
then agree on 12 alone. The passing class property includes that control.

The reduced placement source removes decimal encoding and the choice
between two permitted results. Its only required result is 0.

```cpp
#include <new>
struct X { int same; X(int a, int b) : same(a == b) {} };
int main() { X x(0, 0); int i = 0; ::new (&x) X(++i, ++i); return x.same; }
```

This hand-written control has no seed. With `-std=c++20 -pedantic-errors`
at `-O0` and `-O2`, GCC returned 1 and Clang returned 0. Both Lean
modes gave 0. Keep the strict test on the original two-result version
so it also checks completeness of the exploration.

```sh
out=$(mktemp -d)
g++ -std=c++20 -pedantic-errors -O0 -fdump-tree-gimple="$out/dump" tests/class_argument_order.cpp -o "$out/run"
cat "$out/dump"
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential gcc_pr78734_placement -- --ignored --exact --nocapture
```

### D1 recurrence with a by-value assignment argument, 2026-12-19

The [binary call campaign](fuzz/argument_orders.py) exposed the same
value-capture question when one operand was an assignment. This is a
possible external difference. The model, oracle and kernel proofs agree.
The profile, versions and flags at the top of this file apply. The first
draw below and the boundary ran on base `f7f87cb`, the fresh draw and
proof replays on `bbc9039`, with the new campaign and Order rules.
The reduced source for zero-based draw `427007:1` is

```cpp
int combine0(int lhs0, int rhs0) { return lhs0 + rhs0 * 8; }
int main() {
  int cell0 = 0;
  int out0 = combine0(cell0++, cell0 = 9);
  return cell0 + out0 * 2;
}
```

With initial value `n` from 0 to 7, the permitted triples of first
argument, second argument and final local are `(n,9,9)` and `(9,9,10)`.
N4861 [[expr.call]/7](https://timsong-cpp.github.io/cppwp/n4861/expr.call#7)
and [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
require separate initialization of the two integer parameters in either
order. The evaluations cannot overlap under
[[intro.execution]/8](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#8).
The unsequenced conflict rule in
[[intro.execution]/10](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#10)
therefore does not apply. Postfix increment supplies the old value under
[[expr.post.incr]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.post.incr#1).
The assignment writes 9 before producing its lvalue under
[[expr.ass]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1) and
[[expr.ass]/2](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#2).
The conversion for the second parameter reads 9 under
[[conv.lval]/3.4](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3.4).
The body sees both completed arguments under
[[intro.execution]/11](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#11).
The caller reads the local in the next full-expression under
[[intro.execution]/9](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#9).
All referenced integers are live. Neither permitted parameter lifetime
endpoint affects their values. No intermediate exceeds 208 on these paths.

[CWG 2599](https://cplusplus.github.io/CWG/issues/2599.html) (C++23,
accepted as a DR in November 2022) clarifies for C++20 that initialization
includes evaluating the initializer. The original paragraph 8 already
includes the value computations and effects in this example.
[CWG 2715](https://cplusplus.github.io/CWG/issues/2715.html) (DR, June
2023) clarifies the context of parameter initialization and destruction.
It makes no difference for these two trivial integers.

| Input | Expected and complete `--all` | Fixed | GCC O0 / O2 | Clang O0 / O2 |
|---|---|---:|---|---|
| 427007:1 and minimum | {153, 172} | 153 | 188 / 188 | 153 / 153 |
| edge 2 | {167, 208} | 167 | 210 / 210 | 167 / 167 |
| edge 2 minimum | {27, 208} | 27 | 210 / 210 | 27 / 27 |
| 427021:0 | {88, 91} | 88 | 99 / 99 | 88 / 88 |
| 427021:0 minimum | {81, 91} | 81 | 99 / 99 | 81 / 81 |
| 427031:0 | {67, 208} | 67 | 210 / 210 | 67 / 67 |
| 427031:0 minimum | {27, 208} | 27 | 210 / 210 | 27 / 27 |
| 427031:1 and minimum | {18, 109} | 18 | 110 / 110 | 18 / 18 |

The boundary uses `10*x+y` in place of `x+8*y`. Draw `427021:0` uses
`out+cell` in place of `cell+2*out`. Each replay first preserved the
source, then reduced spelling and padding to style 0 and the initial
integer to 0 while retaining the expression pair and the two out-of-set
observations. Reducing style alone preserved every result. The GCC
numbers are consistent with a second argument of 10, which cannot
arise from either complete initialization order. No inference about
compiler internals or other releases is needed.

Originally these three native mismatches stopped the corresponding
draws before Lean. The revised driver checks the proof independently
even on a mismatch. It preserves strict failure by default. The first
command after the build below exits nonzero on this profile.
`--report-d1` separately reports these native failures and accepts an
exit status of zero only for the exact recorded source digests, compiler
versions, allowed sets and four observations when all proof checks pass.
No result has been added to the C++20 oracle.

```sh
lake build Theseus.Framework.Order
EPHYRA_REPLAY=427007:1 EPHYRA_TESTS=0 python3 fuzz/argument_orders.py --shrink
python3 fuzz/argument_orders.py --edge 2 --shrink --report-d1
EPHYRA_REPLAY=427021:0 EPHYRA_TESTS=0 python3 fuzz/argument_orders.py --shrink --report-d1
```

The last three rows use a fresh seed after the reporting change, base
`becf188`. Both use `10*x+y`. The first uses `cell+2*out`, the second
`out+cell`. Both proofs, including the independent witnesses for each
permitted result, pass. Both source digests are outside the original
eight recorded inputs. The commands below remain strict failures even
with the reporting option on replay.

```sh
EPHYRA_SEED=427031 EPHYRA_TESTS=2 python3 fuzz/argument_orders.py
EPHYRA_REPLAY=427031:0 EPHYRA_TESTS=0 python3 fuzz/argument_orders.py --shrink --report-d1
EPHYRA_REPLAY=427031:1 EPHYRA_TESTS=0 python3 fuzz/argument_orders.py --shrink --report-d1
```

### D1 during development of the clean-run checks, 2026-12-20

The [order campaign](fuzz/argument_orders.py) at `45fe0ec`, with a local
reader change confined to range-client numbering, reached the same
assignment argument case on a new draw, its neighbor and a fresh seed.
These were development points. The command for the first pair included
the earlier replay `427007:1`, which reproduced its row above. The
second invocation used `84026004:1` as the neighbor. The platform,
compiler versions and four profiles at the top of this file apply.

| Point | Style and initial cell | Expected and complete `--all` | Fixed | GCC O0 / O2 | Clang O0 / O2 |
|---|---|---|---:|---|---|
| 84026004:0 | 3, 4 | {107, 208} | 107 | 210 / 210 | 107 / 107 |
| minimum | 0, 0 | {27, 208} | 27 | 210 / 210 | 27 / 27 |
| 84026004:1 | 23, 2 | {83, 91} | 83 | 99 / 99 | 83 / 83 |
| 84026301:0 | 17, 4 | {85, 91} | 85 | 99 / 99 | 85 / 85 |
| minimum for both | 0, 0 | {81, 91} | 81 | 99 / 99 | 81 / 81 |

The same C++20 argument above applies. Each initialization includes its
own value computations and side effects under
[[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8).
The two initializations cannot overlap under
[[intro.execution]/8](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#8).
The old value from
[[expr.post.incr]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.post.incr#1)
and the write followed by the read of 9 under
[[expr.ass]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1) and
[[conv.lval]/3.4](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3.4)
again give precisely `(n,9,9)` or `(9,9,10)`.
[CWG 2599](https://cplusplus.github.io/CWG/issues/2599.html) and
[CWG 2715](https://cplusplus.github.io/CWG/issues/2715.html) apply as
clarifications as discussed above. Neither adds a third outcome.

For the first draw, `cell + 2*(10*x+y)` gives `27+20*n` or 208.
For the other two, `x+8*y+cell` gives `81+n` or 91. Removing padding and
the unrelated declaration and setting the style to zero preserved each
row. Reducing the initial cell to zero then reproduced the existing
edge 2 minimum and the `427021:0` minimum, respectively. Both reductions
preserved the typed shape and the two out-of-set observations. The fixed
run and the complete bounded companion (2,000 fuel and 500,000 nodes)
agreed with the oracle in every case. The proofs and both reachability
witnesses passed, and the singleton control was rejected on each replay.
These remain possible external differences and failed native comparisons.
The [acceptance reader](scripts/framework_accept_plan.py) continues to
reject all three new mismatches. Its reporting exception remains confined
to the previously documented replay.

Run from a built checkout. The following invocations exit nonzero on
this profile. The last three also write `minimum.json` and retain the
intermediate cases.

```sh
export CXX=g++ CLANGXX=clang++-22 LEAN_NUM_THREADS=1
EPHYRA_REPLAY=427007:1 EPHYRA_SEED=84026004 EPHYRA_TESTS=1 python3 -B fuzz/argument_orders.py --report-d1
EPHYRA_REPLAY=84026004:1 EPHYRA_SEED=84026301 EPHYRA_TESTS=1 python3 -B fuzz/argument_orders.py
EPHYRA_REPLAY=84026004:0 EPHYRA_TESTS=0 python3 -B fuzz/argument_orders.py --shrink
EPHYRA_REPLAY=84026004:1 EPHYRA_TESTS=0 python3 -B fuzz/argument_orders.py --shrink
EPHYRA_REPLAY=84026301:0 EPHYRA_TESTS=0 python3 -B fuzz/argument_orders.py --shrink
```

## D2 · Two allowed argument orders

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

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

### Recurrence with a scope guard, 2026-12-19

On the profile and tool versions above, base `47957c6`, the proof
campaign's [guard renderer](fuzz/proof_guard.py) varies only the saved
integer in [this complete source](tests/fixtures/logic/restore.cpp).
Set `int x = 120;` for the first draw below or `int x = 1;` for the
minimum in the reviewed domain. The shorter program at the top of D2
isolates the same choice without cleanup (`pair` in the Rust property).

```sh
EPHYRA_REPLAY=8731209:0 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py guard
EPHYRA_REPLAY=20261218:245 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py guard
EPHYRA_REPLAY=20261218:1 EPHYRA_TESTS=0 EPHYRA_REGRESSIONS_DIR=$(mktemp -d) \
  cargo test --locked --manifest-path fuzz/Cargo.toml --test differential -- --exact argument_order --nocapture
```

| Input | Original oracle | Fixed | Complete `--all` | GCC O0 / O2 | Clang O0 / O2 |
|---|---|---:|---|---|---|
| guard 120 | {239, 243} | 239 | {239, 243} | 243 / 243 | 239 / 239 |
| guard 1 | {1, 5} | 1 | {1, 5} | 5 / 5 | 1 / 1 |
| pair 0 | {1, 10} | 1 | {1, 10} | 10 / 10 | 1 / 1 |

1. The two postfix operations return the pre-increment values and
   increment a live modifiable `int` ([expr.post.incr/1](https://timsong-cpp.github.io/cppwp/n4861/expr.post.incr#1)). Each argument
   initializes its own parameter ([expr.call/7–8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#7)). The two initializations
   cannot overlap, and all argument effects precede the body
   ([intro.execution/8](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#8) and [11](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#11)). Binding the other parameter to `x` neither
   reads nor changes `i` ([dcl.init.ref/5.1.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#5.1.1)). The six permutations give
   just `(a,b) = (0,1)` or `(1,0)`, with `i = 2`. Hence the reduced pair
   returns 1 or 10. There is no unsequenced conflict.
2. For initial `x = n`, construction binds the slot to `x` and copies its
   value into the saved member ([class.base.init/13.3](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#13.3), [conv.lval/3](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3)).
   The assignment through the reference stores `n+1` and the call returns
   that integer into `y` ([expr.ass/1–2](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1), [stmt.return/2](https://timsong-cpp.github.io/cppwp/n4861/stmt.return#2)).
3. In the first order the true arm throws the copied integer. Unwinding
   destroys the one constructed guard before the matching handler takes
   the integer by value ([except.throw/3](https://timsong-cpp.github.io/cppwp/n4861/except.throw#3), [except.ctor/1–2](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#1),
   [except.handle/3](https://timsong-cpp.github.io/cppwp/n4861/except.handle#3) and [15](https://timsong-cpp.github.io/cppwp/n4861/except.handle#15)). In the other order the result is copied before
   local destruction ([stmt.return/3](https://timsong-cpp.github.io/cppwp/n4861/stmt.return#3), [stmt.jump/2](https://timsong-cpp.github.io/cppwp/n4861/stmt.jump#2)). Either way the
   non-throwing destructor writes `n` through the still-live slot exactly
   once. The caller reads the restored cell. It computes `n+(n+1)-2`
   after a catch or `n+(n+1)+2` after return ([expr.add/3](https://timsong-cpp.github.io/cppwp/n4861/expr.add#3)).
   With 1 ≤ n ≤ 126 all intermediate values fit signed int and both
   results fit a byte. The parameter lifetime choice in [expr.call/7](https://timsong-cpp.github.io/cppwp/n4861/expr.call#7)
   cannot affect trivial integer destruction or the lifetime of `x`.

[CWG 2599](https://cplusplus.github.io/CWG/issues/2599.html) (C++23,
accepted as a DR in November 2022) clarifies that evaluating initializer
subexpressions is part of initialization. Here even the direct N4861
wording includes the value and side effect of each scalar increment.
[CWG 1885](https://cplusplus.github.io/CWG/issues/1885.html) (CD4,
DR in 2014) is already reflected in the return sequencing above.
[CWG 2466](https://cplusplus.github.io/CWG/issues/2466.html) (CD6,
DR in 2021) clarifies non-interleaving of function executions and
coroutine segments. No coroutine or intervening invocation is needed to
order these arguments. No later language feature is assumed.

**Permitted difference.** The checked import retains distinct postfix
prvalues, the reference binding, value loads and the destructor exception
specification. The [transition proof](fuzz/GuardCut.lean) splits each
completed walk at resumption with the restored load, retired slots and
the corresponding return or exception. The [clients](fuzz/proof_guard.py)
also witness both outcomes and refute a singleton. All observations are
in the derived set. The model and oracle retain both choices, unchanged
by the proof-mode repairs. There is no outstanding interpretation for
these cases.

The [library reproduction](docs/LibraryReproduction.md#opt-in-campaigns)
at `0bf3078` repeated this choice on all 17 guard inputs. For each
saved value `n` below, the original oracle, complete search and two
kernel witnesses gave exactly `{2*n - 1, 2*n + 3}`. Fixed Theseus and
Clang 22.1.2 selected the lower value. GCC 15.2.0 selected the higher
value. Both optimization levels agreed within each compiler on the
same C++20 Linux LP64 profile. The same derivation and defect resolutions
above apply. No change was needed.

| Seed and zero-based points | Saved values in draw order |
| --- | --- |
| 20261218, 0 through 5 | 110, 97, 25, 67, 52, 9 |
| 8731209, 0 through 5 | 120, 80, 97, 81, 56, 63 |
| 20261219, 0 through 2 | 95, 36, 121 |
| Guard boundaries 0 and 1 | 1, 126 |

```sh
EPHYRA_SEED=20261218 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py guard
EPHYRA_SEED=8731209 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py guard
EPHYRA_SEED=20261219 EPHYRA_TESTS=3 python3 fuzz/proof_campaign.py guard --boundaries
```

### Returning both the callee result and a local observation, 2026-12-19

The other draws from [the D1 campaign](fuzz/argument_orders.py) show
permitted differences. With the same revisions, versions, flags and
profile, each experiment observed the following values at both
optimization levels. Each expected pair equals the complete model set.

| Zero-based draw or edge | Operands | Expected | Fixed and Clang | GCC |
|---|---|---|---:|---:|
| 427007:0 | `i=9, i++` | {208, 203} | 208 | 203 |
| 427007:2 | `i++, i++` | {142, 160} | 142 | 160 |
| 427007:3 | `i++, i++` | {4, 22} | 4 | 22 |
| edge 0 | `i++, i++` | {3, 12} | 3 | 12 |
| edge 1 | `i=9, i++` | {172, 139} | 172 | 139 |
| 427021:1 | `i++, i++` | {15, 24} | 15 | 24 |
| 427021:2 | `i=9, i++` | {172, 123} | 172 | 123 |
| 427021:3 | `i=9, i++` | {91, 66} | 91 | 66 |

Under [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8),
[[intro.execution]/8](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#8)
and [[expr.post.incr]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.post.incr#1),
the two increments send `n,n+1` or `n+1,n` and leave `n+2` in the local.
With assignment first in the source, the D1 reasoning on
[[expr.ass]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1) and
[[conv.lval]/3.4](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3.4)
gives `(9,9,10)` or `(9,n,9)`. The same DRs apply. The
[increment](tests/framework/order_post.cpp) and
[assignment](tests/framework/order_set.cpp) fixtures retain these
distinctions in [the kernel checks](tests/framework/Order.lean).
Their witnesses refute singleton claims. The automatic proofs leave
an arithmetic goal at the caller return when an order is omitted.

```sh
python3 fuzz/argument_orders.py --check
EPHYRA_SEED=427007 EPHYRA_TESTS=4 python3 fuzz/argument_orders.py --boundaries --report-d1
EPHYRA_SEED=427021 EPHYRA_TESTS=4 python3 fuzz/argument_orders.py --report-d1
```

## D3 · Comparing a one-past pointer with another object's address

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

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

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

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

The [dynamic counter](tests/heap_failed_row.cpp) reproduces this with
a fixed two-by-two `new[]` and parenthesized row clauses. The first two
constructors complete and the third throws. Starting at 40, Theseus
and Clang return 42. GCC returns 44. This is an unseeded reduction
using the D50 toolchains and flags. Changing the initializer shape
matters. The ordinary dynamic generator uses a runtime bound, explicit
destructor tags and a different constructor. Its second-row failures
pass. The strict `heap_failed_row` test retains the fixed reduction.
The same prefix rule applies on both storage durations.

The [braced reduction](tests/heap_braced_failure.cpp) initializes three
elements and throws from the omitted fourth. N4861
[except.ctor]/2–3 requires three destructor calls. Both model searches
completed with just 3. With `-std=c++20`, GCC 15.2 returned 5 at `-O0`
and 3 at `-O2`. Clang 22.1.2 returned 3 at both levels. Changing only
the [outer bound to a local variable](tests/heap_runtime_failure.cpp)
gave 3 in all four configurations. The fixed-bound result at `-O0`
is consistent with the earlier extra row cleanup. This is a synthetic
unseeded control for D21, independent of the arithmetic in D70.

For both explicit and omitted local failures at slot four, the new
[exact check](fuzz/tests/differential/local_arrays.rs) expects three
entry/completion pairs, entry and failure of slot four, then destruction
of slots three, two and one. The fixed model and Clang accepted the
eleven events. GCC rejected the history at both levels. Separate
counting probes gave 13 events for GCC and 11 for the model and Clang.
A count alone cannot identify the extra events. These are raw strict
mismatches. Incomplete model searches cannot exclude other runs.
Preserve the earlier reports and replay these three additional checks with

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --ignored --exact gcc_row_exact_explicit gcc_row_exact_default heap_braced_failure --nocapture --test-threads=1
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

On the working tree based on `d148ad0`, the new regression in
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

A hand-written probe on the local initialization extension of `d148ad0`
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

## D26 · Clang destroys a temporary before initializing the scalar

A fixed sweep of 128 local initializer programs gave 14 disagreements
in 512 native executions. All 14 were Clang runs of shape 6 in the
original generator. Seven tuples gave the temporary destructor a
nonzero increment. The other tuple used zero and could not distinguish
the two orders. The sweep used no random seed. The strict property
retains the original shape. The first corresponding input at seed
20261218 is iteration 8, `(6,41,8,true)`. The function returns 41
and its argument temporary adds 9 to the destination. Ephyra shrank
the replay to `(6,0,0,true)`. There the function returns 0 and the
destructor adds 1. Theseus and GCC returned 1, Clang returned 0.

A reduction removes the function, the reference parameter and the read
of the previous value. It leaves a single store in the destructor.

```cpp
struct Last { int* p; ~Last() { *p = 42; } };
int main() { int x = (Last{&x}, 1); return x; }
```

| Case | GCC 15.2.0 -O0 | GCC -O2 | Clang 22.1.2 -O0 | Clang -O2 | Theseus | Required |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Seed 20261218, iteration 8 | 50 | 50 | 41 | 41 | 50 | 50 |
| Reduced pointer case | 42 | 42 | 1 | 1 | 42 | 42 |
| Reference member, `int x=(Last{x},0)` | 42 | 42 | 0 | 0 | 42 | 42 |
| Separate declaration and assignment | 42 | 42 | 42 | 42 | 42 | 42 |

Each native result above repeated 30 times with `-std=c++20 -pedantic-errors`
on the target at the top of this log. The ordinary harness uses
`-std=c++20` and the same optimization levels. The reference variant
replaces `int* p` with `int& p` and writes `p=42`. In the last row
the reduced program declares `int x;` and then executes
`x=(Last{&x},1);`.

N4861 [[basic.scope.pdecl]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.scope.pdecl#1)
and [[basic.life]/6–7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#6)
permit saving the address without accessing the scalar. Its initialization
belongs to the full-expression under
[[intro.execution]/5](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#5).
Temporary destruction is the last step under
[[class.temporary]/4](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#4).
The original temporary bound to a function parameter survives through the
call under [[class.temporary]/6.9](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.9).
The destructor therefore writes after the scalar has received its initial value.

The strict test first ran on `0068abe`, where Theseus rejected the
self-reference. The same test now reports 42. The
[CLI regression](tests/inplace_scalar_cleanup.cpp) also expects 42
when the function returns 40 and the destructor adds 2.

This appears to be a Clang code generation defect. Clang's AST retains
the declaration identity, the bound temporary and `ExprWithCleanups`
around the initializer. On the reduction,
`clang++-22 -std=c++20 -O0 -S -emit-llvm` emits the destructor call
before the store of 1 to the same destination. The GCC dump from
`g++ -std=c++20 -O0 -fdump-tree-gimple -c` assigns 1 first and calls the
destructor in the following cleanup. The scope of the compiler defect
beyond these local scalars remains open.

The [ordinary generator](fuzz/tests/differential/inplace.rs) still exercises
a temporary that saves the local's pointer and one that updates a completed
aggregate. Both variants agree on all four native configurations. The
two strict checks keep the required scalar answers. Reproduce them separately.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential clang_inplace_cleanup_minimal -- --ignored --exact --nocapture
EPHYRA_REPLAY=20261218:8 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential clang_inplace_cleanup_campaign -- --ignored --exact --nocapture
```

## D27 · Calling a member before the bases are initialized

A hand-written lifetime probe on `0068abe` reduced to this case.
No seed was involved.

```cpp
struct B { B(int) {} };
struct D : B {
    int f() { return 0; }
    D() : B(f()) {}
};
int main() { D d; }
```

Theseus with `--trace` reported `ok 0`. The trace invoked `f` while
evaluating the argument to `B`, before entering the base constructor.
Calling through a helper or from the initializer for a second base
produced the same result. The reduced case has no self-reference
in the local declaration and no uninitialized data read.

This is a missing interpreter check. N4861
[[class.base.init]/16](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#16)
makes a member call on the object under construction undefined at this
point, even if it returns a constant. The check must follow the receiver
through helper calls until all base initializers complete. A call in a
later data member initializer is legal. The CLI regressions in
[tests/cli.py](tests/cli.py) require `member call before base initialization`
for the early calls and 42 for the later one. Only the latter ran
natively. Both compilers named above returned 42 at both optimization
levels with `-std=c++20 -pedantic-errors -ffp-contract=off`.

The corrected check uses the current construction phase. All four
early calls now fail, including an inherited member of an already
initialized first base called while evaluating the second base's
argument. The later call still returns 42.

## D28 · A default member initializer destroyed a temporary too early

A hand-written probe on `0068abe` used a temporary in an aggregate's
default member initializer. Removing the helper call left this reduction.
No random seed was involved.

```cpp
struct T { int& n; ~T() { n = 42; } };
struct E { int& n; int x = T{n}.n; int y = n; };
int main() { int n = 0; E e{n}; return n - e.y; }
```

With `-std=c++20 -pedantic-errors -ffp-contract=off`, GCC 15.2.0 returned
42 and Clang 22.1.2 returned 0 at both `-O0` and `-O2`. Theseus also
returned 0 before the fix. Clang's unoptimized LLVM IR calls the
destructor before storing `x` and loading the value for `y`.

N4861 [[intro.execution]/3–5](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#3)
includes the default member initializers in the aggregate's enclosing
full-expression. Under
[[class.temporary]/4](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#4)
the temporary survives until that expression finishes. Thus `y` receives
0 and the destructor then sets `n` to 42. In a constructor such as
`E(int& k) : n(k) {}`, the member initializations have separate boundaries
under [[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init).
Both compilers then agree that `y` receives 42.

This was a Theseus translation and lifetime error and appears to be a
Clang 22 defect. The saved [frontend regression](tests/frontend.lean)
first failed because the aggregate had no caller-scoped default expressions.
The reader now stores the omitted elements on the record. The machine
changes the receiver while evaluating them and preserves the enclosing
cleanup boundary. Theseus now returns 42 for the reduction, the analogous
array of two aggregates and the constructor control that returns `e.y`.
Other Clang versions remain untested.

The [strict comparisons](fuzz/tests/differential.rs) preserve the
disagreement with Clang. The first command runs the reduction. The second
replays array input `(11,4,7,true)` at seed and index `20261218:5`. It
expects 8 and shrinks to `(11,0,0,true)`, where Theseus and GCC return
1 and Clang returns 0. All nine strict cases showed this pattern at both
optimization levels.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential clang_default_member_cleanup_minimal -- --ignored --exact --nocapture
EPHYRA_REPLAY=20261218:5 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential clang_default_member_cleanup_array -- --ignored --exact --nocapture
```

## D29 · Writing to a later member during initialization

A second hand-written probe on `0068abe` reduced to this example.
No seed was involved.

```cpp
struct C { int a, b; C() : a(b = 42), b(1) {} };
int main() { C c; return c.a; }
```

Theseus with `--trace` returned `ok 42`. The assignment ran before the
first member initializer completed. Making `b` an array and assigning
to `b[0]` had the same effect. Both versions also succeeded through
a pointer saved in an earlier member, even with a default-initialized
scalar between the pointer and the assignment.

This is an interpreter lifetime bug. Under N4861
[[class.base.init]/9,13](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#9),
members are initialized in declaration order. Even an omitted scalar
has a position in this order. Under
[[basic.life]/1,7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1),
a store through a glvalue before the target's initialization completes
has undefined behavior. Allocating storage and saving its address must
leave the later member inaccessible for both reads and writes.

The [CLI probes](tests/cli.py) require `outside its lifetime` for the
premature stores. The positive control writes to an omitted scalar
whose turn has passed and reads the saved pointer only after the target
array is initialized. GCC and Clang at both levels returned 42 for
this control with `-std=c++20 -pedantic-errors -ffp-contract=off`. The
undefined programs were checked only in Theseus.

All six early stores now fail. The legal store still returns 42. A
read of the omitted scalar before the store reports an indeterminate
value, which distinguishes an uninitialized live member from a later
member whose lifetime has yet to start.

## D30 · A nested aggregate was invisible until completion

Two hand-written probes for the declaration-time lifetime extension
on top of `0068abe` exposed the same missing identity. No seed was
involved. One saves the address of a later member. The other reads a
completed field of a member which is still being initialized.

```cpp
struct A { int n; };
struct X { A* p; A a; };
int main() { X x{&x.a, {42}}; return x.p->n; }
```

```cpp
struct A { int a, b; };
struct X { A x; };
int main() { X r{{40, r.x.a + 2}}; return r.x.b; }
```

GCC and Clang at the versions above returned 42 for both reductions
at `-O0` and `-O2` with `-std=c++20 -pedantic-errors -ffp-contract=off`.
The first CLI supporting self-reference reported `use of uninitialized
member` on the pointer case and the longer
[nested aggregate regression](tests/inplace_aggregate.cpp).
The front end preserved the member selections. The interpreter
attached the inner object to its enclosing record only on completion.

Under N4861 [[class.cdtor]/3](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#3),
construction of the enclosing `x` has started when the first example
forms the address of its direct member `a`. The pointer is used to
read a value only after initialization. In the second,
[[dcl.init.aggr]/6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6)
sequences initialization of `a` before that of `b`. The fix reserves
the inner record's identity up front and starts construction in that
slot. Both reductions and the saved regression now return 42.
Premature reads and writes still fail in [tests/cli.py](tests/cli.py).

The tests leave a narrower distinction open. Writing `&x.a.n` in
the first initializer would form a pointer to a direct member of
`a` before construction of `a` itself has started. The trivial
class example in [[class.cdtor]/1](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#1)
uses static storage, where [[basic.start.static]/2](https://timsong-cpp.github.io/cppwp/n4861/basic.start.static#2)
can provide earlier zero-initialization. A direct reference binding
to `x.a.n` need not form a pointer or read a value, a distinction
relevant to [[basic.life]/7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#7)
and [CWG 453](https://cplusplus.github.io/CWG/issues/453.html).
Theseus currently rejects both deeper designations. Neither serves
as an exact native oracle.

## D31 · Nested aggregate temporaries finished in a different order from allocation

A hand-written variant of D28 passed an aggregate temporary to a reference
parameter. Removing the call, the reference and all default member
initializers reduced the failure to a single class. This occurred in the
development tree based on `0068abe` after enabling direct initialization
of flat aggregates. No seed was involved.

```cpp
struct E { int x; ~E() {} };
int main() { return E{E{42}.x}.x; }
```

GCC 15.2.0 and Clang 22.1.2 each returned 42 at `-O0` and `-O2` with
`-std=c++20 -pedantic-errors -ffp-contract=off`. The saved
[frontend test](tests/frontend.lean) first failed with
`object outside its lifetime`. The CLI trace showed both registrations,
then a cleanup that retired the inner object before its destructor ran.

This is an interpreter error. The outer object needs storage first,
but its initialization finishes last. Under N4861
[[class.temporary]/4,7](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#7)
both temporaries survive until the end of the full-expression. The outer
one is destroyed first. A second test makes that order observable.

```cpp
struct E { int& log; int n; ~E() { log = 10 * log + n; } };
int main() { int log = 0; E{log, E{log, 2}.n + 2}; return log; }
```

Both compilers returned 42 in all four configurations. Theseus reported
the same lifetime violation as in the reduction. The cleanup algorithm
had used the order of storage reservations to retire objects between
registered destructors, even when those objects had their own pending
destructors. Registration now moves the completed object to the front
of the scope's cleanup order. Both reductions and the original call
through a reference parameter now return 42 in Theseus. The lifetime
issue in these cases is resolved. The compiler disagreement for the
default member initializer in the original call remains covered by D28.

## D32 · A base conversion needs both storage identity and a valid path

These two hand-written reductions used the declaration-time lifetime
extension recorded in `4ad1dea`. The initial probes had no seed.

```cpp
struct B { int n; B(B* p) : n(p == this ? 42 : 1) {} };
struct D : B { D() : B(this) {} };
int main() { D d; return d.n; }
```

Theseus reported `use of uninitialized member` while converting
`D*` to `B*`. GCC 15.2.0 and Clang 22.1.2 returned 42 at both
`-O0` and `-O2` with `-std=c++20 -pedantic-errors -ffp-contract=off`.
A reference conversion, a second direct base and a direct virtual
base gave the same disagreement. The constructor of `D` has started.
The conversion designates storage for `B` without reading a field or
calling a member function. The comparison uses only pointer identity.

The [generated property](fuzz/tests/differential/base_phases.rs)
reproduced the first failure at `EPHYRA_REPLAY=20261218:0`.
It shrank the direct virtual case `(2, 55, 0, false)` to
`(0, 0, 0, false)`. This version saves the pointer, checks it after
construction and adds one to a field set to zero. All four native
runs returned 1. Theseus rejected the conversion again.

```cpp
struct V {};
struct Left : virtual V {};
struct Right : virtual V { Right(V*) {} };
struct D : Left, Right { D() : Right(this) {} };
int main() { D d; }
```

Here Theseus returned `ok 0`. The conversion to the shared `V` takes
place before `Right` begins construction. A second regression performs
the same conversion in the destructor of `Left`, after the destructor
of `Right` finishes. It also returned `ok 0`. These are undefined
behavior probes. Neither ran natively.

N4861 [[class.cdtor]/3](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#3)
requires construction to have started, and destruction still to be
incomplete, for the source and every base on the way to the target
that derives from that target. For the first reduction only `D` must
have started. For the second that set includes both `Left` and
`Right`. Selecting the completed `Left` branch first makes a
[different conversion](tests/inplace_base_branch.cpp) legal. The
[constructor](tests/inplace_base_joint.cpp) and
[destructor](tests/inplace_base_teardown.cpp) of `Right` also test
the period when both branches qualify.

Both failures are interpreter defects. The trace shows the intended
base cast. The old store provided a direct base's identity only after
its successful initialization and followed a virtual edge straight
to the shared object without checking the other paths. The
[CLI regressions](tests/cli.py) separate conversion from member
access, include a [throwing derived constructor](tests/inplace_base_throw.cpp)
and check the [early](tests/inplace_base_cross.cpp) and
[late](tests/inplace_base_expired.cpp) virtual conversions independently.

The store now reserves each base with its parent. The
[conversion rule](Theseus/Semantics.lean) also checks the intermediate
subobjects of the static source on every path to a shared target.
The [kernel example](Theseus/Examples.lean) proves the first result is
42. The early and late shared conversions now both produce lifetime
diagnostics, and the generated replay agrees with the four native runs.
This leaves a separate question about storage left behind by an already
destroyed target, as opposed to a destroyed intermediate.

## D33 · An address remains usable during sibling teardown

On `78afc9f`, the following hand-written case reported an object
outside its lifetime while forming the address of a direct member.

```cpp
struct D;
struct B { ~B() {} };
B* address(D*);
struct A { D* p; ~A() { address(p); } };
struct D { A a; B b; };
B* address(D* p) { return &p->b; }
int main() { D d{{&d}, {}}; return 42; }
```

GCC 15.2.0 and Clang 22.1.2 returned 42 at both `-O0` and `-O2`
with `-std=c++20 -pedantic-errors -ffp-contract=off`. The
[observable example](examples/retained_address.cpp) also checks that
the saved address is unchanged and that the destructor of `b` ran first.

N4861 [[class.dtor]/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
puts both destructor calls inside the destruction of `D`.
[[basic.stc.inherit]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.stc.inherit#1)
gives both members the storage duration of `D`.
[[class.cdtor]/3](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#3)
permits selecting a direct member from that still-active source.
[[basic.life]/6–7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#6)
allows limited uses of the remaining storage. Reading `b`, calling its
methods or [selecting a field of it](tests/retained_inner.cpp) is invalid.
The same distinction separates a [direct base](tests/retained_base.cpp)
from a [path through a destroyed base](tests/retained_intermediate.cpp).
The invalid cases were checked in Lean alone.

A second reduction exposed the same defect in a failed array initializer.
The [second element](tests/retained_pending.cpp) saves `this` and throws.
Its predecessor compares `&*saved` with `saved` during cleanup. The
four native runs returned 42. The interpreter initially released the
pending block and rejected indirection. The array now owns that block
from constructor entry. Only successful construction adds a destructor
to the completed prefix under
[[except.ctor]/3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3).
The [member array](tests/retained_pending_member.cpp) and
[throwing destructor](tests/retained_dtor_throw.cpp) test both forms
of unwinding. This was a storage-lifetime defect in Theseus.

## D34 · A whole-array view hid a permitted equality

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

This hand-written reduction on `78afc9f` needed no random seed.
The fixed command returned 0. The new `--all` command also listed only
0 and reported the search complete.

```cpp
int main() { int a[1], b[1]; return &a + 1 == &b; }
```

With `-std=c++20 -pedantic-errors -ffp-contract=off`, GCC 15.2.0 returned
1 at `-O0` and 0 at `-O2`. Clang 22.1.2 returned 0 at both levels.
Reversing which array supplied the end address gave 1 only with Clang
at `-O0`. Each binary gave the same answer in three runs.

N4861 [[expr.eq]/3.1](https://timsong-cpp.github.io/cppwp/n4861/expr.eq#3)
permits both results. The pointer in `&a + 1` has an arithmetic extent of
one under [[basic.compound]/3–4](https://timsong-cpp.github.io/cppwp/n4861/basic.compound#3)
and [[expr.add]/4](https://timsong-cpp.github.io/cppwp/n4861/expr.add#4).
The AST preserved address-of, addition and comparison. The loss occurred
in the choice predicate. Creating the view for `&a` gave it a parent
link, so the predicate treated it like a proper subobject. This was a
model defect. The native results were permitted language choices.

[The example](examples/whole_array_equality.cpp) now gives 0 under the
fixed policy and exactly 0 and 1 with `--all`. A separate 128-case sweep
of the [generator](fuzz/tests/differential/whole.rs) initially missed 1
in 48 cases. After the fix every predicted set matched and all 512 native
results belonged to their sets. The regular campaign uses seed 20261218.
[CWG 2302](https://cplusplus.github.io/CWG/issues/2302.html) discusses
adjacent siblings. Their target layout still determines the result.
[CWG 2786](https://cplusplus.github.io/CWG/issues/2786.html) raises a
wording question about subobject addresses at complete-object boundaries.
The generator avoids relying on a proposed resolution of that issue.

## D35 · The hypothetical copy of a class exception

The [syntax-only reduction](tests/exception_copy.cpp) came from checking
the frontend boundary by hand after `fd74827`. There is no random seed.

```cpp
struct E { E() = default; E(const E&) = delete; };
int main() { throw E{}; }
```

GCC 15.2.0 and Clang 22.1.2 accepted this at both `-O0` and `-O2` with
`-std=c++20 -pedantic-errors -ffp-contract=off -fsyntax-only`.
Neither compiler issued a diagnostic. No binary was run. The Clang AST
contains a direct prvalue construction. No runtime copy is required by
[[dcl.init]/17.6.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.1).

There is also a static requirement in N4861
[[except.throw]/5](https://timsong-cpp.github.io/cppwp/n4861/except.throw#5).
A hypothetical copy from an lvalue would select the deleted constructor.
[CWG 2775](https://cplusplus.github.io/CWG/issues/2775.html) discusses
ambiguity about the object in that wording and records a March 2024
resolution specifying a const lvalue and an unrelated context. The
example also fails that test. The compiler acceptance is a potential
conformance discrepancy. Theseus uses the N4861 requirement, admits
a sufficient subset of classes with an implicit copy and reports
`unsupported` here. This is a conservative translation decision. A
general proof of overload resolution and access control is outside the
model. The syntax-only check remains separate from the defined programs.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact exception_copy_requirement --ignored --nocapture
```

## D36 · An independent call between a child and its parent

The [hand-written reduction](examples/nested_calls.cpp) on `684c9b7`
failed the new `nested_call_orders` regression before any random draw.

```cpp
int& g(int& i) { i *= 4; i += 1; return i; }
int f(int& i) { i *= 4; i += 2; return 1; }
int h(int& i) { i *= 4; i += 3; return 2; }
int main() { int i = 0; int n = f(g(i)) + h(i); return n == 3 ? i : 255; }
```

The bodies append digits 1, 2 and 3 in base four. GCC 15.2.0 and
Clang 22.1.2 chose 27 at both `-O0` and `-O2` with
`-std=c++20 -pedantic-errors -ffp-contract=off`. Theseus chose 27 and
reported a complete set of 27 and 54. Clang preserved the nested call
and the returned lvalue. The model treated the whole left operand as one
indivisible call. This omitted 30, the order `g, h, f`.

Under N4861 [[intro.execution]/10–11](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#10)
and [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8),
the bodies cannot overlap and `g` must precede `f`. Passing the reference
does not read the integer. The right operand has no ordering edge to
either body. All three orders are permitted. This was a model defect.

The [chain rules](Theseus/CallChains.lean) recover all three. With
`--arity 2` the search reports an incomplete result. A supplemental
60-case sweep across ten shapes previously missed at least one order
in every case. All 60 sets now match the independent digit oracle and
all 240 native runs returned permitted results. The seeded campaign uses
20261218. Replacing the reference parameter of `f` with a value parameter
can introduce a separate load. Such conversions, receivers and general
multi-argument parents still bound this extension.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact nested_call_orders --nocapture
```

## D37 · The load between two function bodies

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

The [pointer example](examples/argument_conversion.cpp) failed the fixed
case of `converted_call_orders` on `c43a586` before the first random draw.

```cpp
int*& g(int*& p) { ++p; return p; }
int f(int* p) { *p = 1; return 0; }
int h(int*& p) { *p = 2; ++p; return 0; }
int main() {
    int a[3] = {};
    int* p = &a[0];
    int n = f(g(p)) + h(p);
    return 9*a[0] + 3*a[1] + a[2] + n;
}
```

Under N4861 [[intro.execution]/10–11](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#10)
and [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
`h` may execute before or after the
[[conv.lval]/3](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3)
load of the pointer returned by reference. Both increments keep the
pointer in the three-element array. With an
[`int* const&` parameter](tests/converted_reference.cpp), the actual
read moves into `f` under [[dcl.init.ref]/5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#5).

| Order including argument conversion | Pointer copy | Reference binding | [Throwing integer parent](tests/converted_throw.cpp) |
| --- | ---: | ---: | ---: |
| `g`, conversion, `f`, then `h` if still evaluating | 6 | 6 | 11 |
| `g`, conversion, `h`, `f` | 3 | 7 | 51 |
| `g`, `h`, conversion, `f` | 7 | 7 | 55 |
| `h`, `g`, conversion, `f` | 19 | 19 | 77 |

GCC 15.2.0 and Clang 22.1.2 chose the first row in all three programs
with `-std=c++20 -pedantic-errors -ffp-contract=off` at both `-O0` and `-O2`.
The old fixed policy agreed. Its complete search found only the first
and last rows. The typed AST retained the load or qualification conversion,
but the scheduler stopped at the conversion. This was a model defect.

[Call chains](Theseus/CallChains.lean) now retain intervening scalar
conversions as ordered stages. All 75 supplemental sets matched, including
24 same-call controls that already passed. All 300 native executions chose
permitted values. Twelve explicitly sequenced witnesses also produced the
predicted singletons in Lean and all 48 native runs. Those witnesses check
the arithmetic. The standard supplies the ordering constraints. Temporary
materialization and general multi-argument parents remain outside the rule.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact converted_call_orders --nocapture
```

## D38 · Extending a temporary through a reference member

The [saved example](examples/recursive_lifetime.cpp) binds
`const Holder& h = Holder{Log{&n}, &n}`. The two destructors append
4 and 2 to an initially zero counter. Theseus at `3e38af2` gave 24.
GCC 15.2.0 and Clang 22.1.2 at both optimization levels gave 42.
The simpler `struct R{const int& a;}; int main(){const R& r=R{42};return r.a;}`
produced a spurious lifetime fault. These were hand reductions. D38–D40
use `-std=c++20 -pedantic-errors -ffp-contract=off` at `-O0` and `-O2`
on x86-64 Linux.

N4861 [[class.temporary]/6–7](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6)
extends both temporaries recursively. The outer one finishes construction
last and is destroyed first. This was a model defect. Clang identified
the same extending declaration twice. Translation discarded the inner
annotation, so promotion saved only the outer object. A named aggregate
or array with the same member could instead be rejected.

[Promotion](Theseus/Extension.lean) now moves every selected complete
object in its original cleanup order. An [ordinary argument](tests/extended_members.cpp)
still expires after the declaration. In a separate sweep of 22 shapes,
two variants and three numeric inputs, only 15 of 132 programs previously
passed the fixed run. Now all 132 pass in both modes and all 528 native
executions agree. D39 keeps the named destructor disagreement separate.
Deducing an extension from an explicit same-type prvalue when Clang
omits the owner annotation needs an additional translation rule.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact extended_lifetimes --nocapture
```

## D39 · Destruction order of a named aggregate and its referent

Changing only the declaration in D38 to `Holder h{Log{&n}, &n}` produced
a [named reduction](tests/extended_order.cpp). The first unseeded boundary
sweep found this in the named variant of shape 3. GCC 15.2.0 returned 24 at
both levels. Clang 22.1.2 and Theseus returned 42. The two destructors
use independent pointers to the counter. Neither reads the reference.

The reference member extends the temporary under
[[class.temporary]/6](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6).
The reference ends as a scalar would under
[[basic.life]/2](https://timsong-cpp.github.io/cppwp/n4861/basic.life#2).
Its storage duration follows its owner under
[[basic.stc.inherit]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.stc.inherit#1).
The owner's destructor body precedes member teardown under
[[class.dtor]/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14).
Theseus therefore requires 42. This is a potential GCC conformance defect.
The mixed ordering rule in [class.temporary]/7 uses “created” and
[CWG 1634](https://cplusplus.github.io/CWG/issues/1634.html) discusses
the storage duration of temporaries. The decision rests on the lifetime
of the reference member. Both compilers return 42 in D38.

## D40 · A later array element throws after a reference binding

The [hand reduction](tests/extended_failure.cpp) initializes
`const R (&x)[2] = {{D{&n}}, {bad()}}`. The second call throws an integer.
The first referent's destructor is the only writer of 42. GCC 15.2.0 and
Theseus returned 42 after the handler. Clang 22.1.2 returned 0. All four
native configurations repeated their answers twelve times. A single
aggregate with two direct clauses and a discarded array control both
returned 42 everywhere. Clang's emitted cleanup on the exceptional path
omitted the first destructor in the nested case. GCC included it.

The first binding is complete by
[[dcl.init.aggr]/6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6)
and [[dcl.init.list]/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4).
Under [[except.ctor]/2–3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#2)
and [[class.temporary]/4,6](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#4),
unwinding ends the binding and cleans up the completed temporary.
See [CWG 2257](https://cplusplus.github.io/CWG/issues/2257.html).
The incomplete enclosing array has no complete-object cleanup.
This appears to be a Clang conformance defect. The reduction has no
default member initializer or self-reference. Both strict tests retain
42 and reproduce the disagreement on the recorded toolchains.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --ignored --exact named_aggregate_cleanup extended_array_failure --nocapture
```

## D41 · Same-type aggregate prvalues lost a reference-member lifetime

[The reduction](tests/prvalue_result.cpp) starts with `n = 42` and uses
`R x = R{D{&n}}`. The only field of `R` is `const D& d`. The destructor of
`D` sets the counter to zero. The return statement reads it before leaving
the scope. No operation reads the reference after the declaration.

| Hand reduction | Theseus at `22606dc` | GCC 15.2.0 | Clang 22.1.2 | Model now |
| --- | ---: | ---: | ---: | ---: |
| Direct braces `R x{D{&n}}` | 42 | 42 | 42 | 42 |
| Explicit prvalue `R x = R{D{&n}}` | 0 | 42 | 0 | 42 |
| Array element `R x[1]{R{D{&n}}}` | 0 | 42 | 0 | 42 |
| [Conditional prvalue](tests/prvalue_conditional.cpp) | 42 | 0 | 42 | 42 |

D41 and D42 used `-std=c++20 -pedantic-errors -ffp-contract=off` at
`-O0` and `-O2` on x86-64 Linux. Each pair of optimizations agreed.
The hand reductions have no random seed. A separate 152-program matrix
used all shapes of [the generator](fuzz/tests/differential/prvalues.rs),
both toggles and the numeric endpoints `(0,0)` and `(63,8)`.
The 80 controls agreed in all four native configurations. Among the
remaining 72 cases, 56 gave the D41 split and 16 the D42 split.
The fixed policy and complete search now match each of the 152 predicted
singletons. Before the fix, 28 of the 36 smaller Lean-only regressions
failed in both modes.

N4861 [[dcl.init]/17.6.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.1)
and [[expr.type.conv]/2](https://timsong-cpp.github.io/cppwp/n4861/expr.type.conv#2)
give the prvalue the named object as its result. The same-type list
case also uses [[dcl.init.list]/3.2](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#3.2).
There is one `R`. The reference binds directly to the materialized `D`
under [[class.temporary]/6](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6).
See [CWG 1697](https://cplusplus.github.io/CWG/issues/1697.html).

Clang supplied full-expression metadata without an extending declaration
for the explicit prvalue. Trusting that metadata was a Theseus translation
defect. The result also suggests a Clang conformance defect. The translator
now recovers the path through the actual aggregate destination, including
array elements and nested fields. It stops at a reference field access,
an ordinary argument, a constructor, a pointer indirection or a
new-initializer. [The call control](examples/prvalue_argument.cpp) still
destroys its argument at the end of the declaration.

## D42 · Selecting an aggregate prvalue reverses the compiler split

[Replace the initializer](tests/prvalue_conditional.cpp) by
`n ? R{D{&n}} : R{D{&n}}`. Both possible temporaries carry Clang's
automatic annotation. Only one branch runs. The selected operand
initializes the result object under
[[expr.cond]/7.1](https://timsong-cpp.github.io/cppwp/n4861/expr.cond#7.1).
As in D41 the referent survives through the return expression.
GCC's zero appears to be a conformance defect. The strict oracle remains
42, including when the two operands have identical source effects.

A separate outer comma expression `R x = (0, R{D{&n}})` gave 0 on both
compilers. [[expr.comma]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.comma#1)
specifies the resulting type, value and category. Its wording about the
result object is less explicit than [expr.cond]/7.1. The rule for a
glvalue comma in [class.temporary]/6.8 does not settle this prvalue
question. Theseus reports a located exclusion when that route requires
recovering missing lifetime metadata. No native outcome is adopted for it.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact prvalue_lifetimes prvalue_results_lean_only --nocapture
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --ignored --exact clang_prvalue_result gcc_prvalue_conditional --nocapture
```

## D43 · A reference can select an existing object

[The conditional](examples/selected_lifetime.cpp) selects either a local
object or a temporary through a cast. In the latter case a destructor
appends 2 after the block has written 4. In the former case the local
must survive the inner block, so the log is still 4. The example checks
both branches and returns 42. Theseus at `fe9d927` rejected the declaration
even when the local was selected. GCC 15.2.0 and Clang 22.1.2 returned
42 on x86-64 Linux. The hand reductions in D43–D45 use no random seed.
All native observations below repeated at `-O0` and `-O2` with
`-std=c++20 -pedantic-errors -ffp-contract=off`.

[[expr.cond]/5](https://timsong-cpp.github.io/cppwp/n4861/expr.cond#5)
preserves a common glvalue category. N4861
[[class.temporary]/6.6–6.8](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.6)
permits the qualifying casts, glvalue conditional and right operand of a
glvalue comma. For a [base reference](tests/glvalue_base.cpp) the
most-derived object persists under
[[dcl.init.ref]/5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#5).
In a [call returning a reference](tests/glvalue_call.cpp), the argument
expires at the declaration even though the other branch could extend
a temporary. Unconditionally promoting the final glvalue would either
reject the local or keep the call argument alive.

This was missing coverage in translation and the reference rule.
The machine now transfers only roots marked on the executed path. A
separate sweep of all 18 generator shapes, two choices and three input
pairs went from 9 successful programs and 99 exclusions to 108 successful
programs in both modes. All 432 native observations agreed. The ordinary
suite includes [a comma control](tests/glvalue_comma.cpp) and keeps
four expired-alias checks Lean-only.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact glvalue_lifetimes glvalue_diagnostics --nocapture
```

## D44 · A reversed array subscript followed by member access

In the [one-element reduction](tests/glvalue_reversed.cpp),
`const int& x = 0[A{{&n, 1}}].i` binds a subobject of a temporary array.
An element destructor sets `n` to zero. GCC 15.2.0 returned 0. Clang 22.1.2
and Theseus returned 42. Neither the reference nor its referent is read
after initialization. The forward form `A{{&n, 1}}[0].i` and a direct
binding to `0[A{{&n, 1}}]` give 42 everywhere. A two-dimensional
`D[1][1]` with two reversed subscripts reproduces the split without
member access.

Either operand can be the array under
[[expr.sub]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.sub#1).
The subscript and non-reference member both preserve the path under
[[class.temporary]/6.3–6.4](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.3).
The index is constant, so operand sequencing cannot explain the result.
GCC's intermediate representation runs the destructor before loading
the counter. This appears to be a GCC conformance defect. The strict
result stays 42. Across 96 hand probes of reference paths, 39 previous
exclusions now execute and 13 reversed-subscript variants disagree
with GCC. All 96 fixed and complete Lean results agree with Clang.

## D45 · Adding zero to an array pointer before indirection

The [two-element reduction](tests/glvalue_zero_offset.cpp) uses
`const D& x = *(A{{&n}, {&n}} + 0)`. Each destructor increments the
counter. GCC 15.2.0 returned 0, Clang 22.1.2 and Theseus returned 2.
Changing only the offset to 1 gives 2 everywhere. The initial unseeded
boundary sweep found the difference at shape 11, inputs `(0,0,false)`.
The conventional generator uses the nonzero control. A separate strict
reproducer keeps the original zero offset.

The result address is in bounds for either offset. Array decay,
[[expr.add]](https://timsong-cpp.github.io/cppwp/n4861/expr.add)
and [[expr.unary.op]](https://timsong-cpp.github.io/cppwp/n4861/expr.unary.op)
do not supply a qualifying path under
[[class.temporary]/6](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6).
Both elements are destroyed at the end of the full-expression.
The program reads only the counter. This appears to be a GCC conformance
defect. D44 and D45 keep separate oracles because the former requires
extension and the latter requires immediate cleanup.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --ignored --exact gcc_reversed_subscript gcc_zero_offset_temporary --nocapture
```

## D46 · An omitted class element in a parenthesized aggregate

In [the reduction](tests/paren_value.cpp), `Box` has an integer and a
`Leaf`. A temporary created while initializing `Leaf::y` sets the earlier
member `x` to 42 on destruction. The next member `z` reads `x`.
The return expression reads `box.leaf.z` while the box is alive.

| Initializer | Theseus | GCC 15.2.0 | Clang 22.1.2 |
| --- | ---: | ---: | ---: |
| `Box box(1)` | 42 | 0 | 42 |
| `Box box(1, Leaf())` | 42 | 42 | 42 |
| `Box box(1)` with `Leaf() = default` in the class | 42 | 42 | 42 |
| `Box box{1}` | 0 | 0 | 42 |

D46–D48 are hand reductions on x86-64 Linux, with no random seed.
The flags were `-std=c++20 -pedantic-errors -ffp-contract=off` at
`-O0` and `-O2`. Both optimization levels gave the same results.
The pre-extension interpreter at `2ce0046` rejected the parenthesized
initializers. The fixed and complete Lean results now agree in each case.

The omitted member has no default member initializer. N4861
[[dcl.init]/17.6.2.2](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.2.2)
requires value-initialization. Under
[[dcl.init]/8.1.2](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#8.1.2)
the nontrivial implicit default constructor runs after zero-initialization.
It performs the same initializations as an empty user-written constructor
under [[class.default.ctor]](https://timsong-cpp.github.io/cppwp/n4861/class.default.ctor).
Each member initialization has its own full-expression in that constructor
under [[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init)
and [[intro.execution]/5](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#5).
The destructor therefore runs before `z` is initialized. GCC's original
tree shows a single cleanup point enclosing both assignments. This
appears to be a GCC conformance defect. The explicit spelling and
defaulted-constructor controls narrow it to the implicit case.

In the braced control [[dcl.init.aggr]/5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#5)
copy-initializes the omitted aggregate from an empty list. Its defaults
share a full-expression. This reproduces [D28](#d28--a-default-member-initializer-destroyed-a-temporary-too-early)
in Clang. [A direct parenthesized default](tests/paren_dmi.cpp) also
reproduces D28. There the defaults belong directly to the outer aggregate.
GCC and Theseus return 42 and Clang returns 0 for `n - box.y`.
These cases test different placements of the full-expression boundary.

## D47 · A braced subobject inside a parenthesized aggregate

In [the class reduction](tests/paren_nested.cpp), `Outer o(Inner{D{n}})`
initializes the sole by-value member of `Outer`. The only reference is
a member of `Inner`. The destructor of `D` changes the counter from 42
to 0. The program never reads the reference. Both compilers return 0.
Their intermediate code destroys `D` before reading the counter. The
same happens with `Inner a[1](Inner{D{n}})`. The model returns 42 for
both. With direct braces `Outer o{{D{n}}}` all three return 42.

The elements in [[dcl.init.aggr]/2](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#2)
are direct bases and direct non-static data members. The exception in
[[class.temporary]/6.10](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.10)
applies to reference elements of a class initialized with parentheses.
Here the outer element is an object. Its own braced initialization
directly binds the reference, including when a same-type prvalue supplies
that object under [[dcl.init]/17.6.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.1).
There is no intervening function parameter. The model continues the
result path through the by-value element and extends `D`. Changing
`Inner{D{n}}` to `Inner(D{n})` gives 0 everywhere.

This suggests conformance defects in both compilers on this reading.
The general note about reference binding in [dcl.init] does not spell
out the nested case. An explicit clarification of the reach of /6.10
would help. The strict test keeps the direct-element reading.

## D48 · A braced clause in a parenthesized array

[The array reduction](tests/paren_nested_array.cpp) uses
`Inner a[1]({D{n}})`. Clang and Theseus return 42. GCC returns 0.
Replacing the bare braced clause with an explicit `Inner` prvalue
reproduces D47 in both compilers. Direct array braces give 42 everywhere.

This syntax needs a qualification. N4861
[[dcl.init]/14](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#14)
requires a single expression for a non-class type. A braced clause is
not an expression. The specific array rule in
[[dcl.init]/17.5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.5)
describes a list of elements. We apply [CWG 2708](https://cplusplus.github.io/CWG/issues/2708.html),
accepted as a defect resolution in June 2023, to this C++20 case.
The array has no direct reference member. The element is initialized
with braces and the materialization lasts for the lifetime of its
reference member. GCC's result appears inconsistent with that reading.
This classification assumes the defect resolution.

Run all four strict reductions with the original flags. A mismatch
remains a test failure and stays outside the passing differential totals.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --ignored --exact paren_default_cleanup paren_omitted_class paren_nested_binding paren_array_binding --nocapture --test-threads=1
```

## D49 · A reference bound by an omitted default member initializer

This unseeded control uses the D46 flags, target and versions.

```cpp
struct D { int* p; ~D() { *p = 0; } };
struct E { int* p; const D& d = D{p}; };
int main() { int n = 42; E x(&n); return n; }
```

Clang returned 42 and GCC returned 0 at both optimization levels.
Clang attached the extension to the field declaration. The open
[CWG issue 2669](https://cplusplus.github.io/CWG/issues/2669.html)
discusses this specific distinction between a supplied reference element
and a default member initializer. See N4861
[[class.base.init]](https://timsong-cpp.github.io/cppwp/n4861/class.base.init)
and [[class.temporary]/6.10](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.10).
We classify this as a wording question. The [frontend test](tests/frontend.lean)
requires a located exclusion for a default that binds such a temporary.
A reference default that aliases an earlier live field has no such
materialization and remains covered.

## D50 · An invalid length precedes the initializer

D50–D52 and the dynamic D21 control are hand reductions from the
array boundary sweep, with no random seed. The target is x86-64 Linux.
GCC 15.2.0 and Clang 22.1.2 used `-std=c++20 -pedantic-errors -ffp-contract=off`
at `-O0` and `-O2`. The passing generated suite uses seed 20261218.

In [the braced case](tests/array_bound_throw.cpp), `n` is a non-constant
integer with value zero. Evaluating `new int[n]{fail()}` must skip
`fail()`, which would throw 7. In [the parenthesized case](tests/array_bound_rethrow.cpp)
the length exception passes through a catch-all, rethrow and a local
destructor before the outer handler reads the counter.

| Form | Theseus | GCC both | Clang -O0 | Clang -O2 |
| --- | ---: | ---: | ---: | ---: |
| Braced | 42 | 42 | 42 | 7 |
| Parenthesized with rethrow | 42 | 42 | 42 | 0 |

Under N4861 [[expr.new]/9.4–9.6.2](https://timsong-cpp.github.io/cppwp/n4861/expr.new#9.4)
the excess braced clause makes the length invalid. The ordinary throwing
form must raise an exception matching `std::bad_array_new_length`.
[CWG 3011](https://cplusplus.github.io/CWG/issues/3011.html) extends
the test to the parenthesized list. Permitted allocation elision does
not authorize evaluating a skipped initializer. The optimized braced
case throws the integer in Clang's IR. We classify this as a potential
Clang conformance defect. The stage responsible remains open.

Theseus at `a9edd3d` also returned 7 for braces, a model defect.
It scheduled the initializer before allocation. Separately, converting
[a signed negative bound](tests/array_negative.cpp) to unsigned too early
produced an unsupported allocation limit. Both now use the pre-conversion
check and the exception path. Exact fit reaches the integer throw.
Twelve Lean-only combinations cover both forms, two prefix sizes and
lengths −1, 0 and 1. Native strict tests use only zero lengths.

## D51 · The explicit default constructor of an omitted array element

[The reduction](tests/heap_explicit_default.cpp) supplies one element
to `new E[n](E(40))`, where `n` is two. The explicit default constructor
sets the other value to two. Theseus and Clang return 42. GCC rejects
the program at both levels because list initialization would use an
explicit constructor. A fixed bound of two gives the same disagreement.
With a fixed exact fit of one and `E(42)`, all three return 42.
With braces and an omitted element, both compilers reject the source.

N4861 [[dcl.init]/17.5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.5)
value-initializes remaining elements for the parenthesized form.
See [CWG 2102](https://cplusplus.github.io/CWG/issues/2102.html) for
hypothetical element checks and the final wording of
[CWG 3011](https://cplusplus.github.io/CWG/issues/3011.html) for which
initialization applies. The explicit constructor is eligible. This looks
like a GCC conformance issue. Whether other GCC releases agree is open.

## D52 · An omitted row with default member initializers

[The reduction](tests/heap_omitted_row.cpp) uses
`struct E { int n = 42; };` and reads `p[0][1].n` after
`new E[1][2]{}`. Theseus and GCC return 42. Clang returned 0 at
`-O0` and 232 in one optimized run. Its optimized IR returns
`undef`, so the last number is not a stable prediction.

In a native-only control, `int count = 40;` at namespace scope and
`int n = ++count;` in the class let us observe the number of initializers
without reading an element. GCC returns 42 and Clang 41 at both levels.
An explicit empty row, trailing `()` or shape `[2][1]` gives 42
everywhere. The namespace variable is outside our translation subset.
Clang's JSON supplies a repeated row initializer. The Lean reader applies
the inner initializer to both elements.

N4861 [[dcl.init.aggr]/5–6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#5)
recursively initializes omitted aggregate elements. Both objects
have a default member initializer. We classify the missing second
effect as a potential Clang conformance defect. Its scope beyond the
recorded shapes is unknown.

These five strict tests retain their required answers and fail on the
recorded compilers. They are separate from the passing campaign.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --ignored --exact short_array_before_initializer short_array_rethrow heap_explicit_default heap_omitted_row heap_failed_row --nocapture --test-threads=1
```

## D53 · A class array with no rows

In [the reduction](examples/empty_rows.cpp), `new E[0][2]{}` has no
first row. The default constructor would throw if reached. The valid
empty allocation is deleted and the program returns 42. This is a
hand reduction with the D50 target, versions and flags. GCC and Clang
returned 42 in all four runs. Theseus at `23085fb` rejected the program
with “missing class initializer”. A variable bound of zero and a fixed
zero with `()` both worked.

Clang emits no row filler for the fixed braced case. The old route
mistook that absence for a missing class initializer even when the
number of required initializers was zero. This was a model coverage
defect. Under N4861 [[expr.new]/9](https://timsong-cpp.github.io/cppwp/n4861/expr.new#9)
the allocation still takes place. The empty case now bypasses only
row construction. Constructor eligibility remains a frontend check.
See [CWG 2102](https://cplusplus.github.io/CWG/issues/2102.html).
A sweep over two to four dimensions found nine such exclusions in
36 cases. All now give the predicted results in both Lean modes and
all 144 native executions.

A separate constant-evaluation probe asked for the implicit zero
suffix of a parenthesized `new int[n](42)` with `n == 2`. Clang 22
did not complete AST production for this input. This leaves the
constant-evaluation comparison for that case unresolved. The exact-fit
control is covered separately. We draw no runtime conclusion from
the frontend failure.

## D54 · An element outlives its referent during rollback

In [the independent-counter reduction](tests/rollback_order.cpp), the
first element of `R a[2]{{D{&n}, &n}, {bad(), &n}}` completes and the
second initializer throws. The element destructor appends 4 and the
temporary destructor appends 2. Each uses its own pointer to a live
counter. No native test relies on reading through a disputed reference.

| Case | Theseus before | Theseus now | GCC 15.2.0 | Clang 22.1.2 |
| --- | ---: | ---: | ---: | ---: |
| Throw in the next element | 24 | 42 | 24 | 4 |
| Same failure with a reference-bound array | 24 | 42 | 24 | 4 |
| Completed named array, normal exit | 42 | 42 | 24 | 42 |
| Ordinary temporary passed through a call | 24 | 24 | 24 | 24 |
| First element fails after binding | 2 | 2 | 2 | 2 |

These are unseeded reductions on x86-64 Linux with
`-std=c++20 -pedantic-errors -ffp-contract=off`. Each compiler gave
the same result at `-O0` and `-O2`. A 27-source sweep compared both
Lean modes and 108 native runs. It included a wrapper, failure in the
same or the next row and mixtures with unrelated arguments. The latter
probe relative order and do not establish a universal native oracle.

Under N4861 [[dcl.init.aggr]/6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6)
the first element completes before the next clause. The reference
inside it persists through the destructor body by
[[class.temporary]/6](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6),
[[basic.life]/2](https://timsong-cpp.github.io/cppwp/n4861/basic.life#2)
and [[class.dtor]/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14).
The note in [[except.ctor]/3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3)
about an unfinished object's reference member applies to the pending
element. The completed first element still has to be destroyed.

This exposed a Theseus model defect. At `21c5d2b`, the array rollback
entry retained its reservation order until the entire array succeeded.
[Reading the reference in Lean](examples/rollback_reference.cpp) then
produced a spurious lifetime fault. On successful attachment, Theseus
now orders the array action before the already extended referents.
An unattached second initializer can still contribute its own temporary
ahead of that action. A two-element base-four log changes from 54 to
57 when the second binding completes but the second element fails.

The GCC order resembles D39 and the missing Clang effect resembles
D40. Both are potential conformance defects under that lifetime reading.
The broader storage-duration question in D39 remains open. The
[finite domain](fuzz/tests/differential/rollback.rs) has 28 cases in
both Lean modes. Twenty failed before this fix. Three controls run
against both compilers. The last command deliberately reproduces the
remaining disagreement.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact array_rollback_controls array_rollback_lean_only --nocapture
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --ignored --exact array_rollback_order --nocapture
```

## D55 · Evaluating a placement initializer

This unseeded [retry](examples/placement_retry.cpp) saves 7, increments
a separate counter and throws 34 from the initializer. The handler
reuses the same storage and returns 42. In the [nested reduction](tests/placement_nested.cpp)
a throw interrupts both pending placements. The handler must be able
to reuse both slots. At `be2bfb6` the frontend required a literal or
empty initializer. Both examples now return 42 in fixed and exhaustive
bounded execution. GCC 15.2.0 and Clang 22.1.2 agree at `-O0` and `-O2`
on x86-64 Linux with `-std=c++20 -pedantic-errors -ffp-contract=off`.

Under N4861 [[expr.new]/23,25,28](https://timsong-cpp.github.io/cppwp/n4861/expr.new#23)
and [[new.delete.placement]/1–3,7–9](https://timsong-cpp.github.io/cppwp/n4861/new.delete.placement),
the placement operator supplies the address and its matching delete
does nothing on failure. We apply [CWG 2721](https://cplusplus.github.io/CWG/issues/2721.html)
to [[basic.life]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1).
The old lifetime ends before evaluation of the new-initializer.
Neither a [load through the old pointer](tests/placement_read.cpp)
nor a [load after failure](tests/placement_failed.cpp) can recover
the former value. These cases run only in Lean.

This was a coverage exclusion. A separate unseeded sweep used four
value pairs and both choices of prior explicit destruction across 26
shapes. Both Lean modes previously rejected 80 of 208 defined cases.
All now pass. Both native compilers agreed on all 832 runs using
`-std=c++20 -pedantic-errors` at both optimization levels. No compiler
disagreement was observed. The same pending slot cannot be recursively
reserved in this model. Reproduce the seeded property and diagnostics with

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact scalar_replacement placement_diagnostics --test-threads=1 --nocapture
```

## D56 · Placement without an initializer

In [the control](examples/placement_default.cpp) a reference assigns
40 after `::new (&x) int`. A later `::new (&x) int()` supplies zero.
Lean at `d3e34e7` rejected the first placement with “expected a
placement argument and initializer”. Clang emits just one child and
no initializer style. This was a translation coverage exclusion. Both
Lean modes now give 42, matching GCC 15.2.0 and Clang 22.1.2 on x86-64
Linux at `-O0` and `-O2` with `-std=c++20 -pedantic-errors -ffp-contract=off`.

N4861 [[expr.new]/22.1](https://timsong-cpp.github.io/cppwp/n4861/expr.new#22.1)
and [[basic.indet]/1–2](https://timsong-cpp.github.io/cppwp/n4861/basic.indet)
support a live, indeterminate object. See [the treatment of prior
contents](DESIGN.md#is-a-default-initialized-replacement-readable).
The [early read](tests/placement_indeterminate.cpp) is checked only in Lean.

The unseeded sweep used all 34 shapes, both settings for explicit
lifetime end and input pairs (0,0), (39,2), (58,6) and (63,8).
The old CLI excluded 64 of 272 defined cases. All now pass both Lean
modes. GCC and Clang agreed in 1,088 runs with the same optimization
levels and `-std=c++20 -pedantic-errors`. The D55 command replays the
expanded property and its 20 separate diagnostics.

## D57 · Completion could overwrite a live automatic array

This is a model invariant defect found by an unseeded Lean probe.
At `70ef834`, the following sequence returned zero. The final fill
was accepted after an ordinary write to a completed array.

```lean
import Theseus.Memory
open Theseus in
def repeated : Except Fault Value := do
  let m ← ({} : Memory).array "a" 2 [] .uninit (some .int)
  let .loc a ← m.lookup "a" | throw (.unsupported "missing")
  let mid ← m.beginArray a (.array .int 2)
  let live ← mid.fillScalarTail a 0 .uninit
  let written ← live.write (.loc a) (.num 42)
  let again ← written.fillScalarTail a 0 (.num 0)
  again.load (.loc a)
```

No well-formed source is known to schedule this second completion.
N4861 [[dcl.init]/7](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#7)
and [[basic.life]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1)
give each cell one lifetime here. The primitive now rejects the second
request with `invalid scalar array suffix`. The
[guards](tests/memory.lean) include the first and last cells, an empty
suffix, and the largest supported abstract bound. `fillScalarTail_auto`
proves rejection for any subsequent start and fill value in the
completion state. This result applies to automatic arrays. The separate
member operation has additional uses during aggregate initialization.

The [defined control](examples/default_cells.cpp) writes one cell above
the 32-bit range and reads an independently zero-initialized array.
Both Lean modes and GCC 15.2.0 and Clang 22.1.2 on x86-64 Linux returned
42 with `-std=c++20 -pedantic-errors -ffp-contract=off` at `-O0` and
`-O2`. No native test attempts the invalid second operation or reads
an [indeterminate neighbor](tests/default_neighbor.cpp).

## D58 · Selecting a replacement through a reference

The following unseeded control was outside the translation subset at
`51081cf`. The reader rejected the reference at the placement argument
with “expected a direct mutable automatic int local in main”.

```cpp
#include <new>
int main() {
  int x = 3;
  int& r = x;
  ::new (&r) int(42);
  return x;
}
```

The [conditional control](examples/placement_reference.cpp) also failed
at the pseudo-destructor. Clang retains each reference's own declaration
ID. The initializer selects the referent once under N4861
[[dcl.init.ref]/2,5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#2)
and [[expr.cond]/5](https://timsong-cpp.github.io/cppwp/n4861/expr.cond#5).
The [resolution rules](DESIGN.md#which-object-does-placement-through-a-reference-replace)
check the owner's exact address before destruction or reuse. The
[initialization gap](tests/placement_reference_read.cpp) still forbids
a read through the original name. That input runs only in Lean.

Classification is a coverage exclusion. Both Lean modes now return 42
on the defined controls, as do GCC 15.2.0 and Clang 22.1.2 on x86-64
Linux at `-O0` and `-O2` with `-std=c++20 -pedantic-errors`.
An unseeded sweep used all 12 [reference shapes](fuzz/tests/differential/placement.rs),
both settings for explicit destruction and input pairs (0,0), (39,2),
(58,6) and (63,8). The previous CLI rejected all 96 defined cases.
All now agree in both Lean modes and 384 native runs. Nine diagnostic
inputs were checked separately in both Lean modes. Indirect destinations
and references to subobjects remain outside the subset.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact reference_placement reference_placement_diagnostics --test-threads=1 --nocapture
```

## D59 · Replacing an automatic class

The reduced control is independent of the generator.

```cpp
#include <new>
struct X {};
int main() { X x; ::new (&x) X; return 42; }
```

The previous CLI at `1d58e1c` rejected the record definition following
`#include <new>` in this control and [the example](examples/class_replacement.cpp).
The reduced source now gives 42 in both Lean modes and all four native
configurations below. The remaining question is how to preserve cleanup
of independently destructible members during replacement.
It also rejected the [headerless destructor call](tests/class_owed.cpp).
These were coverage exclusions. The declaration and placement now
identify the same complete object and ordinary fields. An explicit call
ends the lifetime while retaining storage. An exception before publication
permits a retry. See [the rules and limits](DESIGN.md#which-destructor-runs-after-class-replacement).

An unseeded sweep used all 14 [class shapes](fuzz/tests/differential/class_placement.rs),
both settings for explicit destruction and pairs (0,0), (39,2), (58,6)
and (63,8). The old CLI rejected all 112 defined sources. Both Lean modes
now agree with the expected result and all 448 runs of GCC 15.2.0 and
Clang 22.1.2 with `-std=c++20 -pedantic-errors` at `-O0` and `-O2`.
The separate [throwing destructor](tests/class_destructor_retry.cpp)
and the example each return 42 on the same four configurations.
The 12 invalid cases run only in Lean. The saved
[unwinding case](tests/class_owed_unwind.cpp) checks that the later
variable is destroyed before the missing implicit call is diagnosed.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact class_replacement class_placement_diagnostics --test-threads=1 --nocapture
```

## D60 · A directive hidden by the source filter

The former header route accepted both of the following directives in
`main` after `#include <new>`. In each case `N n = 42; return n;` ran as
if a plain local declaration had appeared.

```cpp
/* // */ #define N int
/* // */ %:define N int
```

This is a frontend admission defect. The source filter treated the
`//` inside a block comment as the start of a line comment. Under N4861
[[lex.phases]/1](https://timsong-cpp.github.io/cppwp/n4861/lex.phases#1)
and [[lex.digraph]](https://timsong-cpp.github.io/cppwp/n4861/lex.digraph)
both directives are visible to preprocessing. The
[reader](Theseus/Frontend/Clang.lean) now conservatively rejects directives
and splices in that route, including class definitions. The
[frontend checks](tests/frontend.lean) cover both spellings in the original
main-only route. This does not provide a general preprocessor.

## D61 · Class replacement through a reference

Adding one reference to the D59 control isolates the target check.

```cpp
#include <new>
struct X {};
int main() { X x; X& r = x; ::new (&r) X; return 42; }
```

At `b32e850` a named `X&` could observe a replacement but could not
select its destination. The reduced source above now gives 42 in both
Lean modes and all four native configurations below. Whether an arbitrary
pointer selects a suitable complete object is still outside this frontend.
The [reference example](examples/class_reference.cpp)
was rejected at the placement address. This was a coverage exclusion.
Under N4861 [expr.type]/1 and [dcl.init.ref]/2,5, the expression denotes
the selected object. Its original declaration retains the implicit call
under [basic.life]/9. See the [owner and alias rules](DESIGN.md#which-scope-owns-a-class-selected-through-a-reference).

The sweep used all 12 [reference shapes](fuzz/tests/differential/class_placement.rs),
both settings for explicit destruction and pairs (0,0), (39,2), (58,6)
and (63,8). The previous CLI rejected all 96 defined cases. Rewriting
only the targets to name their owners gave the expected results on the
previous CLI. The actual sources now agree in both Lean modes and all
384 runs of GCC 15.2.0 and Clang 22.1.2 with `-std=c++20 -pedantic-errors`
at `-O0` and `-O2`. Both compilers and both Lean modes also returned 42
on the example and the [nested control](tests/class_reference_nested.cpp).
The ten invalid inputs ran only in Lean. No new compiler disagreement
appeared.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact class_reference_placement class_reference_diagnostics --test-threads=1 --nocapture
```

## D62 · Two permitted orders of replacement arguments

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

In [the constructor example](examples/class_order.cpp), the first two
placements establish `x.n = 4` and `y.n = 2` whichever parameter is
initialized first. Each subsequent placement reads the other member.
N4861 [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
permits either complete parameter initialization first.

| Source | First argument first | Second argument first | GCC -O0 and -O2 | Clang -O0 and -O2 |
| --- | ---: | ---: | ---: | ---: |
| [Add one to the peer](examples/class_order.cpp) | 34 | 65 | 65 | 34 |
| [Copy the peer](tests/class_copy_order.cpp) | 7 | 42 | 42 | 7 |

These differences are permitted language choices. The copy case removes
the arithmetic and the independent pair. Both controls are handwritten.
The generated campaign uses seed 20261218. At iteration zero its input
27 selects parentheses and initial values (3,3). The two scores are
45 and 54. Iteration 31 selects 81, braces and (1,2), requiring 34.
Both replays passed without changing the oracle. Both complete Lean
sets match the two columns of permitted results. The fixed policy
selects the first argument first. For the copy case there is also a
[kernel proof](Theseus/Examples.lean) of the complete set.

A separate sweep covered all 128 inputs of `class_argument_orders`.
Each of the 64 parenthesized cases had two results. GCC chose the second
argument first throughout, while Clang chose the first. All 64 braced
controls had just the first order under
[[dcl.init.list]/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4).
Both Lean modes and 512 runs of GCC 15.2.0 and Clang 22.1.2 with
`-std=c++20 -pedantic-errors` at `-O0` and `-O2` respected those sets.
This does not predict the choices of another build or compiler.

```sh
.lake/build/bin/theseus --all examples/class_order.cpp
.lake/build/bin/theseus --all tests/class_copy_order.cpp
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_argument_orders -- --exact --nocapture
```

## D63 · Replacing an owner with class members

```cpp
#include <new>
struct E { int n; };
struct X { E e; X(int n) : e{n} {} };
int main() { X x(0); int* p = &x.e.n; ::new (&x) X(42); return *p; }
```

At `c405a33` the frontend rejected this destination at `x` with
`class lifetime target requires scalar fields`. This was a coverage gap.
Under N4861 [[basic.life]/8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8)
the ordinary subobjects correspond recursively. Both Lean modes and
GCC 15.2.0 and Clang 22.1.2 at `-std=c++20 -pedantic-errors`, `-O0` and
`-O2` now return 42. The [longer case](examples/class_member_replacement.cpp)
adds a throwing intermediate constructor and retry. The failed attempt
destroys the entry that appended 4. The successful one appends 2 on exit.

The [generator](fuzz/tests/differential/class_member_placement.rs) has 12
shapes. We crossed both explicit-destruction settings with argument pairs
(0,0), (39,5), (58,6) and (63,8). The old CLI rejected all 96 replacements.
Ten controls with a fresh owner passed in both modes. The updated CLI
passed 192 defined checks and 24 checks for twelve invalid sources.
All 384 native executions of the defined set agreed. The seeded 64 draws
reached every shape. Iteration 56 selects (8,45,4,false), which fails in
the last member and retries after the first member has unwound. The oracle
excludes programs depending on effects of an omitted destructor under
N4861 [basic.life]/5. Direct placement into a member remains unsupported.

```sh
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_member_replacement -- --exact --nocapture
```

## D64 · An unused deleted default constructor

```cpp
struct D { int n; D(int i) : n(i) {} };
struct X { D d; X() = default; X(int i) : d(i) {} };
int main() { X x(42); return x.d.n; }
```

The handwritten reduction removes even the placement operation from
[the saved example](examples/deleted_default.cpp). At `bb5c205`, Theseus
expected an inline body for the unused default constructor. Clang marks
the defaulted declaration as deleted because `D` lacks a default
constructor. Its presence does not invalidate the selected overload
under N4861 [[class.default.ctor]/2](https://timsong-cpp.github.io/cppwp/n4861/class.default.ctor#2)
and [[dcl.fct.def.delete]/2](https://timsong-cpp.github.io/cppwp/n4861/dcl.fct.def.delete#2).

This was a frontend defect. Commit `71f59e1` excludes both encodings of
deleted functions from callable definitions. It also avoids generating a
default constructor from field defaults alone. The reduction and example
return 42 in both modes and with GCC 15.2.0 and Clang 22.1.2 at `-O0`
and `-O2` in C++20 mode. Clang warns about the defaulted declaration.
Four positive controls also returned 42 in all 16 native runs. Three
selections of a deleted function failed translation on both compilers.
The D63 replay includes the saved example as a fixed check.

## D65 · A temporary throws after construction

A temporary bound to a constructor parameter has a throwing destructor.
The constructor of `E` has returned before that temporary is destroyed.
Only the destructor of `E` increments a separate live counter. The first
two handwritten reductions remove placement, flags and the retry. The
local version also removes the enclosing class. All compiler columns
show the common result of `-O0` and `-O2` with `-std=c++20`.

| Source | Theseus fixed and complete set | GCC 15.2.0 | Clang 22.1.2 |
| --- | ---: | ---: | ---: |
| [Local](tests/local_temporary_throw.cpp) | 1 | 1 | 0 |
| [Direct member](tests/member_temporary_throw.cpp) | 1 | 0 | 0 |
| [Replacement and retry](tests/replacement_temporary_throw.cpp) | 23 | 12 | 12 |

The replacement case explicitly destroys the original object and repairs
the owner before its implicit destruction. Its tens digit records the
counter on entering the handler. Its units digit includes the successful
replacement's final cleanup. No observation reads a disputed object.

N4861 [[intro.execution]/5](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#5)
includes initialization in the full-expression.
[[class.base.init]/7](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#7)
treats each member initializer as a full-expression.
[[class.temporary]/4](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#4)
places temporary destruction last. Theseus therefore considers the object
constructed under [[dcl.init]/21](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#21)
and applies [[except.ctor]/2–3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#2).
The [adoption and rollback proofs](Theseus/MemberRollback.lean) show why
the child is already pending when its argument temporary throws.

**Open conformance disagreement.** The question is whether completion
for this purpose includes all end-of-full-expression cleanup. The draft
does not explicitly settle that timing here. The strict checks retain
the earlier completion interpretation. Compiler agreement on the member
case does not resolve the local split. These cases have no generator
seed. The command fixes the harness seed for reproducibility.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential temporary_throw -- --ignored --nocapture --test-threads=1
```

## D66 · A second exception escapes cleanup

At `71f59e1`, a completed member threw during constructor rollback.
The [Lean-only reduction](tests/class_cleanup_sibling.cpp) reached an
invalid sibling store and reported a null pointer at line 5 instead of
terminating. A trace of the [replacement case](tests/class_member_terminate.cpp)
showed that `finishClass` still ran after the second throw. The same late
stop affected [rethrow](tests/class_cleanup_rethrow.cpp), a
[class exception](tests/class_cleanup_object.cpp) and an
[invalid array bound](tests/class_cleanup_bound.cpp).

This was a model defect. Under N4861
[[except.terminate]/1–2](https://timsong-cpp.github.io/cppwp/n4861/except.terminate#2)
a destructor escaping during unwinding requires immediate termination.
The new [search](Theseus/ExceptionSearch.lean) checks for a matching
handler before the suspended exception. All four escaping cases now
stop in the throwing step with exactly one destruction action. A
[locally caught throw](tests/class_cleanup_caught.cpp) still permits
the earlier member to run and the outer handler to receive the original
exception. That control returns 42 in both modes and all four native runs.

These are handwritten cases. GCC 15.2.0 and Clang 22.1.2 in C++20 mode
at both optimization levels aborted on the object and rethrow controls.
The test excludes native termination text and signal details from its
oracle. The sentinel and invalid bound ran only in Lean, with native
syntax checks. See also [D50](#d50--an-invalid-length-precedes-the-initializer).

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact termination class_exception_lifetimes --test-threads=1 --nocapture
```

A later [paired reduction](docs/Rollback.md#independent-executable-checks)
makes the earlier member's action a defined addition. The model proves
the exact entry words with and without the escaping throw. In both
programs the earlier member is still live when the later one writes
40. Only the returning path enters the earlier destructor. The new
termination case is checked in Lean only.

## D67 · Argument order through a deep member

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

The [example](examples/tree_order.cpp) saves an integer reference into
one tree and a pointer into the other. Independent replacements must
first give 42. A second pair of replacements adds one to the value read
from the other tree. The [eight controls](fuzz/tests/differential/tree_order.rs)
also vary the initial values, remove the addition or use braces.
All destructors are trivial. These differences are permitted choices.

| Initial pair | Operation | Parentheses, complete set | GCC | Clang | Braces, all three |
| --- | --- | --- | ---: | ---: | ---: |
| 4, 2 | Copy | 22, 44 | 44 | 22 | 22 |
| 4, 2 | Add one | 34, 65 | 65 | 34 | 34 |
| 1, 7 | Copy | 11, 77 | 11 | 77 | 77 |
| 1, 7 | Add one | 32, 89 | 32 | 89 | 89 |

The direct sweep used GCC 15.2.0 and Clang 22.1.2 with
`-std=c++20 -pedantic-errors` at `-O0` and `-O2`. Fixed Lean chose the
left initializer first. Default and larger-budget searches produced the
same complete sets. Both native configurations of each compiler agreed.
These eight cases are deterministic. The seed controls the other 32
draws of `class_argument_orders`.

A further reduction keeps the deep field but removes the saved aliases,
addition, initial replacement pair and score calculation.

```cpp
#include <new>
struct Leaf { int n; };
struct Branch { Leaf leaf; };
struct Root { Branch branch; Root(int v) : branch{{v}} {} };
struct Pair { Pair(Root*, Root*) {} };
int main() {
  Root x(42);
  Root y(7);
  Pair p(::new (&x) Root(y.branch.leaf.n), ::new (&y) Root(x.branch.leaf.n));
  return x.branch.leaf.n;
}
```

GCC returned 42 and Clang returned 7. Changing just the outer `Pair`
initializer to braces forced 7. The corresponding [kernel examples](Theseus/Examples.lean)
give exactly {7, 42} and {7} under N4861
[[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
and [[dcl.init.list]/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4).
The saved aliases in the larger case rely on recursive transparent
replacement under [[basic.life]/8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8).
The [exchange theorem](Theseus/TreeExchange.lean) covers lifetime
operations on separate trees. Reads of the other tree lie outside its
hypotheses.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_argument_orders -- --exact --nocapture
```

## D68 · An unwrapped glvalue was read too early

See the [2026-12-19 replay table](#permitted-choices-revisited-on-2026-12-19).

From the evaluation-order review, fixed reproducer, no random seed.
At `dc84b84`, `theseus --all examples/order_load.cpp` reported complete
with just 1. Wrapping the left operand in a by-value identity function
([source](examples/order_load_id.cpp)) already gave 1 and 2.

```cpp
int& g(int& x) { x = 1; return x; }
int h(int& x) { x = 2; return 0; }
int main() { int x = 0; return g(x) + h(x); }
```

Under N4861 [intro.execution]/10–11, [expr.call]/8,14 and [conv.lval]/3
the returned glvalue precedes its read. The other body may run before
both events, between them or after both. Only the middle case gives 2.
Copying into an identity parameter preserves both possibilities.
GCC 15.2.0 and Clang 22.1.2 on x86-64 Linux, each with `-std=c++20`
at `-O0` and `-O2`, returned 1 for both files. This is a **model
omission** even though all eight native results fall inside the old sets.
The outer conversion blocked decomposition into call chains.

## D69 · A throwing operand masked a ready operator

From the same review and revision, fixed inputs, no seed. Neither source
is a native oracle. [Division first](examples/order_fault_left.cpp) gave
only 42 under `--all`. [Throw first](examples/order_fault_right.cpp)
gave 42 and a division-by-zero fault. Both searches reported complete.

```cpp
int f() { return 1; }
int g() { return 0; }
int h() { throw 1; }
int main() { try { return f() / g() + h(); } catch (int) { return 42; } }
```

N4861 [intro.execution]/10–11 requires both operand values before the
division. An independent call need not precede it. Either the throw
transfers control to the handler ([except.throw]/2) or the division
first reaches UB ([expr.mul]/4). The same reasoning applies with the
summands exchanged. Replaying every operator after all leaves hid the
fault on one side, a **model omission**. Under [intro.abstract]/5 a
possible undefined execution removes implementation obligations for
this input. No claim excluding a native result follows.

The [context and result proofs](docs/Evaluation.md) now cover D68 and D69.
Both load programs have exactly the modeled normal set {1, 2}. Each sum
with division has exactly the ordinary result 42 and one located UB
diagnostic. The frontend tests check the grouping and the conversion sites.

## D70 · A checksum could hide a missing destructor

**Validation defect.** The old standalone array log started at 34,
appended event digits by multiplying by five and adding the next digit,
then took the remainder modulo 251 with offset zero. The expected word
`12344321`, the shorter `1234432` and the longer `123443211` all give
188. An exit byte could therefore hide a missing or repeated final
destruction. This arithmetic counterexample requires no compiler.

The [new cases](fuzz/tests/differential/trace_check.rs) retain all three
histories, assert the collision and inject the corresponding event words
into the same bounded checker as the array fixtures. They also change
order, kind, slot, generation and events past saturation. The four valid
controls return 1 and all nine mutations return 0 in Theseus, GCC 15.2
and Clang 22.1.2 at both levels. These are mutations of data, so the
native checks never execute a deliberately invalid destructor call.
[The proof](Theseus/TraceCheck.lean) characterizes acceptance by exact
word equality. The old generator survives only as an archived D21 replay.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact exact_lifetime_histories exact_local_rollback_model --nocapture --test-threads=1
```

## Permitted choices revisited on 2026-12-19

These are recurrences in the serial differential suite at `47957c65b6b4dfd5a75292d249848ce3098020f1`.
Use the x86-64 Linux LP64 target and versions above, with `-std=c++20` throughout.
Publication also uses `-pthread`. Native pairs are `-O0 / -O2`.
Each row shows the campaign oracle and the **complete** Theseus `--all`
set, which coincided at 500,000 nodes and fuel 2,000. The fixed choice
and each individual native result lie in that set. The baseline passed
145 tests with 80 ignored. These rows group equivalent draws by rule.
The linked generators and earlier reductions preserve the sources.
For publication the table records the baseline. A new thread schedule
can change any one of its four native observations.

| D | Property and zero-based iteration | Oracle and complete set | Fixed | GCC | Clang |
| --- | --- | --- | ---: | --- | --- |
| D3 | [combinations](fuzz/tests/differential/programs.rs) 5, equality | {0,1} | 0 | 1 / 0 | 0 / 0 |
| D3 | combinations 2, inequality | {0,1} | 1 | 0 / 1 | 1 / 1 |
| D34 | [whole_array_comparisons](fuzz/tests/differential/whole.rs) 1, equality | {0,1} | 0 | 1 / 0 | 0 / 0 |
| D34 | whole_array_comparisons 58, inequality | {0,1} | 1 | 0 / 1 | 1 / 1 |
| D34 | whole_array_comparisons 16, first row | {0,1} | 0 | 0 / 0 | 1 / 0 |
| D12 | [publication](fuzz/tests/differential/library.rs) 7 | {0,192} | 192 | 192 / 0 | 0 / 192 |
| D62 | [class_argument_orders](fuzz/tests/differential.rs) 0, input 27 | {45,54} | 45 | 54 / 54 | 45 / 45 |
| D67 | [tree control](fuzz/tests/differential/tree_order.rs) 1, fixed before that draw | {34,65} | 34 | 65 / 65 | 34 / 34 |
| D2, D37 | [converted_call_orders](fuzz/tests/differential/converted_calls.rs) 3, pointer | {40,53} | 40 | 53 / 53 | 40 / 40 |
| D2, D37 | converted_call_orders 26, const reference | {97,123} | 97 | 123 / 123 | 97 / 97 |
| D2, D37 | converted_call_orders 50, unsigned | {75,101} | 75 | 101 / 101 | 75 / 75 |
| D2, D37 | converted_call_orders 14, throw by value | {87,120} | 120 | 87 / 87 | 120 / 120 |
| D2, D37 | converted_call_orders 34, throw after reference load | {70,103} | 103 | 70 / 70 | 103 / 103 |
| D68 | [evaluation_orders](fuzz/tests/differential/evaluation_order.rs) 15, inner sum | {23,32,41} | 23 | 41 / 41 | 23 / 23 |
| D68 | evaluation_orders 43, inner comma | {36,37,38} | 36 | 38 / 38 | 36 / 36 |

Replay from the repository root after `lake build`. Replaying checks
membership and set equality. The native scheduling choices can vary,
particularly for D12. The D67 control has no random iteration.

```sh
export THESEUS="$PWD/.lake/build/bin/theseus"
export EPHYRA_REGRESSIONS_DIR="$(mktemp -d)"
replay_choice() {
  EPHYRA_REPLAY=20261218:"$2" EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact "$1" --test-threads=1 --nocapture
}
for i in 5 2; do replay_choice combinations "$i"; done
for i in 1 58 16; do replay_choice whole_array_comparisons "$i"; done
replay_choice publication 7
replay_choice class_argument_orders 0
for i in 3 26 50 14 34; do replay_choice converted_call_orders "$i"; done
for i in 15 43; do replay_choice evaluation_orders "$i"; done
```

**D3 and D34.** For `&x + 1 == &y` the scalar locals are 4 and 7.
For the inequality they are 12 and 8. The array cases take a pointer
through a reference to a complete `int[2]` or `int[4]` and compare its
successor with the other complete array's address. In 16, `&b + 1 == a`
uses `int b[4]` and `int a[3][4]`. The first row starts at the matrix's
address under N4861 [[conv.array]/1](https://timsong-cpp.github.io/cppwp/n4861/conv.array#1)
and [[basic.compound]/4](https://timsong-cpp.github.io/cppwp/n4861/basic.compound#4).
Each addition forms a one-past pointer to a singleton whole object
under [[basic.compound]/3](https://timsong-cpp.github.io/cppwp/n4861/basic.compound#3)
and [[expr.add]/4.2](https://timsong-cpp.github.io/cppwp/n4861/expr.add#4.2).
No element is read. The addresses span different complete objects, so
[[expr.eq]/3.1](https://timsong-cpp.github.io/cppwp/n4861/expr.eq#3.1)
allows both truth values. [CWG 1652](https://cplusplus.github.io/CWG/issues/1652.html)
(CD4, DR in 2015) is already reflected here. [CWG 2302](https://cplusplus.github.io/CWG/issues/2302.html)
(NAD) concerns siblings in one object. [CWG 2786](https://cplusplus.github.io/CWG/issues/2786.html)
remains open about subobject boundaries. The first-row case uses the
address represented at the *start* of the matrix and a pointer past a
separate complete array. It needs no proposed change to the end boundary.

**D12.** Substitute 192 in the [publication reduction](examples/publication.cpp).
Assume successful thread creation and joins. Initializations precede thread
entry under [[thread.thread.constr]/7](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.constr#7).
The only flag writes are initialization to zero and a release store of one.
Neither thread must finish before the other begins. The acquire can see
either write under [[intro.races]/14](https://timsong-cpp.github.io/cppwp/n4861/intro.races#14).
Zero skips the payload. One synchronizes with the release under
[[atomics.order]/2](https://timsong-cpp.github.io/cppwp/n4861/atomics.order#2),
making 192 visible. Both joins precede the result read under
[[thread.thread.member]/4](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.member#4).
Neither path races under [[intro.races]/13](https://timsong-cpp.github.io/cppwp/n4861/intro.races#13)
and [[intro.races]/21](https://timsong-cpp.github.io/cppwp/n4861/intro.races#21).
[CWG 1466](https://cplusplus.github.io/CWG/issues/1466.html) (C++14, DR)
removed redundant visible-sequence wording before C++20. Coherence
allows both reads here.

**D62, D67 and D37.** Under [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
and [[intro.execution]/8](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#8)
either whole parameter initialization can precede the other.
[CWG 2599](https://cplusplus.github.io/CWG/issues/2599.html) (C++23,
accepted as a DR in November 2022) clarifies the scope of initialization.
We apply it to C++20 to include the nested argument evaluations. Hence
the two arguments cannot interleave. Braced constructor controls use
[[dcl.init.list]/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4).
[CWG 2284](https://cplusplus.github.io/CWG/issues/2284.html) is open
about a braced argument relative to a postfix expression. These calls
have no such side-effecting designator.

For D62 and D67 each non-allocating placement uses its target's storage
and completes initialization before producing its pointer under
[[new.delete.placement]/2](https://timsong-cpp.github.io/cppwp/n4861/new.delete.placement#2)
and [[expr.new]/22–23](https://timsong-cpp.github.io/cppwp/n4861/expr.new#22).
These trivially destructible objects replace writable objects of the
same type, exactly covering their storage. Corresponding ordinary
members also satisfy [[basic.life]/8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8),
so saved aliases follow the replacements. [CWG 2721](https://cplusplus.github.io/CWG/issues/2721.html)
(CD7, DR in June 2023) puts reuse before initializer evaluation. In these cases it leaves the outcome unchanged. Every
initializer reads only the other live owner or a constant. From (3,3)
the two cross-updates produce (4,5) or (5,4). From (4,2) the deep
case gives (3,4) or (6,5). The decimal encodings give the table.

For D37 the pointer argument in 3 copies the pointer returned by reference.
Evaluating `f(g(p))` before `h(p)` leaves [0,2,0], the reverse [2,0,1].
Both increments remain within three elements. Weights (9,3,1) plus
34 give 40 or 53. In 26 and 50 the magnitude starts at a multiple
of three. Each update triples it and appends digit 1 for `g` or 2
for `h`. The final magnitude and the captured magnitude modulo nine
are (5,1) or (7,7). Weighting by (10,1) and adding 46 or 24 gives
the listed sets. The reference binds directly and loads inside `f`
under [[dcl.init.ref]/5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#5)
and [[conv.lval]/3.4](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3.4).
In 50 negative values convert modulo 2³². Unsigned subtraction from
zero recovers the magnitude by [[conv.integral]/3](https://timsong-cpp.github.io/cppwp/n4861/conv.integral#3)
and [[basic.fundamental]/2](https://timsong-cpp.github.io/cppwp/n4861/basic.fundamental#2).
In 14 and 34 the digits swap. A throw from `f` transfers control to the
matching integer handler under [[except.throw]/2](https://timsong-cpp.github.io/cppwp/n4861/except.throw#2).
Either `h` has already executed, giving (5,5), or the throw prevents
it, giving (2,2). Add 65 or 48. Every signed magnitude stays below 1710.
[CWG 2944](https://cplusplus.github.io/CWG/issues/2944.html) (CD7,
DR in November 2024) addresses unsequenced throws. A single throw
inside one parameter computation already has the required order here.

**D68.** A separate scalar load can likewise move relative to function
bodies. The two reduced expressions are `x + (inc(x) + inc(x))`
and `x + (inc(x), inc(x))`, where `inc(int& x)` adds a constant
and returns one. The outer load can precede both bodies, separate
them or follow both under [[intro.execution]/10–11](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#10).
The actual writes occur within calls. They are sequenced relative
to that load and each other. [CWG 2146](https://cplusplus.github.io/CWG/issues/2146.html)
(CD4, adopted in 2016) uses the memory location in the conflict test,
already reflected in paragraph 10. In 15 read 21, 30 or 39 and add two.
In 43 [[expr.comma]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.comma#1)
orders the two calls and discards the first result. Read 35, 36 or 37
and add one. Neither compiler needed to realize the middle value.

All of these comparisons remain **permitted differences**. Retain every
alternative and the linked regression checks. No oracle or model change
was needed for these recurrences.

## D71 · Assigning through named object pointers

**Frontend coverage gap, resolved.** The first fixed case in
[`tracked_moves`](fuzz/tests/differential.rs) with the
[three-object renderer](fuzz/tests/differential/tracked.rs) stopped at
the first self-assignment on the frontend at `523f5a6`. The run used
seed 623231 with four draws. The failure preceded generated iteration
zero. The initial CLI (SHA-256
`6b52db30eb8f435ed152edca01adfdc86f51a5a4ed5faf93a39d9faf242a8e1a`)
reported `move assignment requires fixed objects and a direct xvalue cast`
at 14:9, exit 2. It reached neither fixed execution nor exploration.
The other operands, heap allocation, observation and second plan can
all be removed while retaining that rejection at 6:3.

```cpp
#include "mini_vector.hpp"
int main() {
  GrowthPlan p;
  Tracked a(7,p);
  Tracked* x = &a;
  *x = static_cast<Tracked&&>(*x);
  return x->value - 7;
}
```

Save this as `move.cpp` and use the
[original header](examples/library/mini_vector.hpp). On the x86-64 Linux
LP64 profile, GCC 15.2.0 and Clang 22.1.2 each returned 0 at both
optimization levels for both sources. The expected set is {0}. For
the reduction, both uses of `x` read the same initialized pointer
under N4861 [[conv.lval]/3](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3).
Both dereferences designate the live object under
[[expr.unary.op]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.unary.op#1).
The right operand designates it as an xvalue under
[[expr.static.cast]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.static.cast#1).
[CWG 232](https://cplusplus.github.io/CWG/issues/232.html) is NAD.
[CWG 2823](https://cplusplus.github.io/CWG/issues/2823.html) and
[CWG 453](https://cplusplus.github.io/CWG/issues/453.html) have CD7 status,
accepted as defect reports in November 2023 and March 2024 respectively.
Applying their indirection and reference-binding clarifications to C++20
leaves this result unchanged. Every pointer used here designates a live
object of the matching type.

[[over.match.oper]/2](https://timsong-cpp.github.io/cppwp/n4861/over.match.oper#2)
and [[expr.ass]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1)
sequence the right operand first. For the admitted operands only ordinary
reads occur before entry, so evaluating the receiver first gives the
same arguments and state. [CWG 2751](https://cplusplus.github.io/CWG/issues/2751.html)
is NAD and concerns parameter destruction. Here the argument binds a
reference with no new tracked object. The selected member checks identity
and skips both writes. The reduction returns 7 minus 7. In the original
case move construction leaves values 0, −128 and 127, each self-assignment
preserves its value and returns the same object, and deletion counts
one object on the second plan and two on the first. All checks return 0.

The [reader](Theseus/Frontend/Expressions.lean) now allows dereferencing a
named ordinary pointer in either of these restricted assignment operands.
[Import controls](tests/header_import.py) cover separate pointers, self,
post-increments and function calls. The comparison receiver restriction
remains unchanged. The fixed run and complete coalesced search on both
sources now return only 0. The initial campaign, replay of the first
generated draw and a fresh 22-draw run all passed, including the four
fixed inputs each time. No generated draw was discarded.

```sh
lake build theseus
for cc in g++ clang++-22; do
  for opt in -O0 -O2; do
    "$cc" -std=c++20 "$opt" -Iexamples/library move.cpp -o ./move && ./move
  done
done
.lake/build/bin/theseus --include examples/library --link examples/library/mini_vector.hpp move.cpp
.lake/build/bin/theseus --all --coalesce --nodes 500000 --fuel 100000 --include examples/library --link examples/library/mini_vector.hpp move.cpp
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
EPHYRA_SEED=623231 EPHYRA_TESTS=4 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential tracked_moves -- --exact --nocapture
EPHYRA_REPLAY=623231:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential tracked_moves -- --exact --nocapture
EPHYRA_SEED=623233 EPHYRA_TESTS=22 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential tracked_moves -- --exact --nocapture
```

## D72 · The first worker launched can acquire the mutex last

**Permitted scheduling difference.** In the [generated FIFO family](fuzz/proof_fifo.py)
the same input returned 2 in four native runs, then both 1 and 2 on
replay. Launching the first thread before the second gives neither worker
priority at the mutex. The independent oracle and both Theseus witnesses
allowed both results from the start. No change to the semantics or oracle
was needed.

The original batch used `280f5b8` with the campaign patch committed as
`58cf68c`. The committed replay and reduction used `fd71ab7`. These are
x86-64 Linux LP64 observations with GCC 15.2.0 and Clang 22.1.2 at
`-std=c++20 -pthread`. Each compiler column gives `-O0 / -O2`. Each script
digit is one command, with 0 for a pop and 1 through 3 for a push of that
value. Native exits report the size after both joins. Theseus used one
fixed schedule per predicted size and checked the entire event log and
exit for each. The table groups recurrences of the same scheduling rule.

| Input | Capacity | Workers | Oracle and witnessed sizes | GCC | Clang |
| --- | ---: | --- | --- | --- | --- |
| `20270131:1` | 2 | `0`, `232` | {1, 2} | 2 / 2 | 2 / 2 |
| Same input on replay | 2 | `0`, `232` | {1, 2} | 2 / 1 | 2 / 1 |
| Committed replay | 2 | `0`, `232` | {1, 2} | 2 / 2 | 2 / 2 |
| `20270201:1` | 1 | `022`, `100` | {0, 1} | 1 / 0 | 0 / 0 |
| Boundary 2 | 3 | `0`, `2` | {0, 1} | 0 / 1 | 1 / 1 |
| Boundary 3 | 1 | `1`, `0` | {0, 1} | 1 / 0 | 0 / 0 |
| Reduced input | 1 | `0`, `1` | {0, 1} | 1 / 0 | 1 / 1 |

The original consumer can acquire the lock before all pushes, between
two of them or after all three. An initial empty pop leaves 123 in its
output and the third push fails. A pop between pushes removes 2 and all
three pushes succeed. These cases end at size 2. A pop after all pushes
removes 2 after the last push has failed, leaving only 3. The generator
fixed the last and first of these orders to witness 1 and 2 respectively.
In the fresh `022` / `100` case, completing the left script first fills
the only slot. The right push then fails and the two pops empty the
queue. Delaying the last left push until after the right script instead
leaves that value in the queue.

The shrinker shortened the push script to `2`, reduced the payload to 1
and reduced capacity to 1. Both one-call intermediates gave 1 in all four
native runs and allowed {0, 1}. The minimum admits no further reduction
retaining both operations. With both calls pending, a successful push
followed by a pop of 1 gives 0. Acquiring for the pop first leaves its
output at 123 and gives 1 after the push. For each one-call pair here
the [scheduler](fuzz/Concurrent.md) completed enumeration of all ten
visible histories, matching the independent checker. For longer scripts
the oracle enumerates all serializations respecting worker order and
the kernel checks the selected paths. The larger scheduler state spaces
were not exhaustively searched.

### C++20 ordering

1. The [runtime](examples/library/parallel_runtime.cpp) starts the workers
   with reference wrappers. These preserve the live objects under
   [refwrap.helpers ¶2](https://timsong-cpp.github.io/cppwp/n4861/refwrap.helpers#2)
   and [refwrap.access ¶1](https://timsong-cpp.github.io/cppwp/n4861/refwrap.access#1).
   Worker arguments are copied for launch and each constructor publishes
   prior initialization to its worker under
   [thread.thread.constr ¶6](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.constr#6)
   and [¶7](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.constr#7).
   Assignments target initially non-joinable handles under
   [thread.thread.assign ¶1](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.assign#1).
   The two output cells are distinct. The array, queue, outputs and mutex
   live through both joins.
2. Per worker, successive commands are sequenced under
   [intro.execution ¶9](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#9).
   Each wrapper evaluates its return operand and initializes the Boolean
   result before its local guard is destroyed under
   [stmt.return ¶3](https://timsong-cpp.github.io/cppwp/n4861/stmt.return#3)
   and [stmt.jump ¶2](https://timsong-cpp.github.io/cppwp/n4861/stmt.jump#2).
   The [queue](examples/library/queue.hpp) read or update therefore
   occurs while the guard owns the mutex.
3. Exclusive ownership and blocking follow from
   [thread.mutex.class ¶1](https://timsong-cpp.github.io/cppwp/n4861/thread.mutex.class#1).
   The mutex operations have one total order. Unlock releases ownership
   and synchronizes with later successful acquisitions under
   [thread.mutex.requirements.mutex ¶5](https://timsong-cpp.github.io/cppwp/n4861/thread.mutex.requirements.mutex#5),
   [¶11](https://timsong-cpp.github.io/cppwp/n4861/thread.mutex.requirements.mutex#11),
   [¶23](https://timsong-cpp.github.io/cppwp/n4861/thread.mutex.requirements.mutex#23)
   and [¶25](https://timsong-cpp.github.io/cppwp/n4861/thread.mutex.requirements.mutex#25).
   Either worker may acquire first.
4. Completion synchronizes with a successful join under
   [thread.thread.member ¶4](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.member#4).
   These edges and same-thread sequencing order every conflicting ordinary
   access, including the final read of count. See
   [intro.races ¶10](https://timsong-cpp.github.io/cppwp/n4861/intro.races#10),
   [¶11](https://timsong-cpp.github.io/cppwp/n4861/intro.races#11),
   [¶13](https://timsong-cpp.github.io/cppwp/n4861/intro.races#13)
   and [¶21](https://timsong-cpp.github.io/cppwp/n4861/intro.races#21).
   The observations assume successful launches, acquisitions and joins.

[CWG 1885](https://cplusplus.github.io/CWG/issues/1885.html) moved to DR in
2014. Its return sequencing is in N4861. [LWG 1033](https://cplusplus.github.io/LWG/issue1033)
(C++11) addressed join effects and [LWG 2309](https://cplusplus.github.io/LWG/issue2309)
(C++17) addressed lock errors. Neither imposes worker priority.
[LWG 4475](https://cplusplus.github.io/LWG/lwg-closed.html#4475) closed as NAD.
[LWG 4519](https://cplusplus.github.io/LWG/lwg-active.html#4519) (SG1) discusses
the connection to atomic modification order and
[LWG 4310](https://cplusplus.github.io/LWG/lwg-active.html#4310) (Core)
discusses the formal treatment of thread synchronization endpoints.
Neither is an adopted change to C++20. This profile uses the explicit
start, join and mutex synchronization clauses above. It assumes no
independent atomic coherence rule for the mutex or scheduling fairness.

### Recurrence in the library reproduction

The clean run at `0bf3078` used the same C++20 profile, flags,
compilers and [runtime](examples/library/parallel_runtime.cpp).
These are all inputs with more than one permitted final size in the
three proof batches. Each set is both the independent prediction and
the set of sizes witnessed by fixed Theseus schedules. Exact event logs
were checked for each witness. GCC and Clang columns give `-O0 / -O2`.

| Input | Capacity | Workers | Sizes | GCC | Clang |
| --- | ---: | --- | --- | --- | --- |
| `20261218:1` | 3 | `20`, `032` | {1, 2} | 2 / 2 | 2 / 2 |
| `20261218:4` | 1 | `33`, `230` | {0, 1} | 0 / 0 | 0 / 0 |
| `20261218:5` | 3 | `332`, `10` | {2, 3} | 2 / 2 | 2 / 2 |
| `8731209:1` | 3 | `03`, `102` | {1, 2} | 2 / 2 | 2 / 1 |
| `20261219:1` | 1 | `01`, `300` | {0, 1} | 0 / 0 | 0 / 0 |
| `20261219:2` | 3 | `010`, `033` | {1, 2} | 2 / 2 | 2 / 2 |
| Boundary 2 | 3 | `0`, `2` | {0, 1} | 1 / 1 | 1 / 1 |
| Boundary 3 | 1 | `1`, `0` | {0, 1} | 0 / 0 | 0 / 0 |
| Boundary 4 | 2 | `111`, `000` | {0, 1, 2} | 0 / 0 | 0 / 0 |
| Boundary 5 | 3 | `333`, `000` | {0, 1, 2, 3} | 0 / 0 | 0 / 0 |

At `8731209:1` the left worker can pop first, keeping 123, then
push 3. The right worker pushes 1, removes 3 and pushes 2. That leaves
two items. If the right worker first pushes 1, the left can remove it
and push 3. The right then removes 3 and pushes 2, leaving one item.
All three pushes fit. Before the right worker tries to pop, it has
already pushed 1. Either that item is still present, so the right pop
succeeds, or the left pop has already succeeded. Thus one or two pops
succeed. The one-push, one-pop minimum above
isolates the same scheduling choice.

For each row the [oracle](fuzz/proof_fifo.py) branches on the next
worker with commands remaining. An enabled push appends if there is room
and otherwise leaves the sequence unchanged. A pop removes the oldest
item if present and otherwise preserves the output. Following both
branches to exhaustion enumerates all order-preserving serializations.
This is complete for the size calculation. The scheduler enumerated
all visible histories for boundaries 2 and 3, ten each. Longer scripts
use selected paths and the arbitrary-prefix refinement proof. The same
C++20 clauses and defect resolutions apply. No guarantee of worker
priority or change to the oracle is warranted.

```sh
EPHYRA_SEED=20261218 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py fifo
EPHYRA_SEED=8731209 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py fifo
EPHYRA_SEED=20261219 EPHYRA_TESTS=3 python3 fuzz/proof_campaign.py fifo --boundaries
```

### Reproduction

Run from the root after `lake build`. The exact native choices may vary.
The reduction exercises the original, each shorter case and the minimum.

```sh
lake build Theseus.Library.Concurrent.FifoExtract Theseus.Library.Concurrent.FifoCleanup Theseus.Library.Concurrent.FifoRun
export THESEUS="$PWD/.lake/build/bin/theseus" THESEUS_FIFO="$PWD/fuzz/fifo-runner"
export CXX=g++ CLANGXX=clang++-22 LEAN_NUM_THREADS=1
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
EPHYRA_SEED=20270131 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py fifo
EPHYRA_REPLAY=20270131:1 EPHYRA_SEED=20270201 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py fifo --boundaries
EPHYRA_REPLAY=20270131:1 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py fifo
PYTHONPATH=fuzz python3 - <<'PY'
from pathlib import Path
from tempfile import mkdtemp
from proof_campaign import Case, exercise

work = Path(mkdtemp())
print(work, flush=True)
c = Case("fifo", 0, 66, 2)
for i in range(4):
    record = {}
    exercise(work / str(i), None, c, True, record)
    print(record["spec"]["allowed"], record["fixed"], record["native"], flush=True)
    if i < 3:
        c = c.candidates()[0]
assert c == Case("fifo", 0, 1, 1) and not c.candidates()
PY
```
