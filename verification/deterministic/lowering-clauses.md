# Ordinary for statements in the validation slice

The project uses ISO/IEC 14882:2020 and the [public N4861 text](https://timsong-cpp.github.io/cppwp/n4861/).
The examples are `for_sum` and `for_find` in
[loops.hpp](../../tests/framework/lowering/loops.hpp). The input hypothesis
for the field read includes a live initialized non-volatile `SearchKey`
object. Scope cleanup here covers trivial automatic objects. The
reference model has a separate premise excluding outstanding class
destructors in the active scopes.

## Control and lifetime

1. The initializer creates `i` once. Its scope includes the test,
   body and increment. Each iteration enters a fresh body scope,
   so `term` or `candidate` is initialized anew. See §8.6.3
   [[stmt.for]/1,3](https://timsong-cpp.github.io/cppwp/n4861/stmt.for),
   §8.6 [[stmt.iter]/2](https://timsong-cpp.github.io/cppwp/n4861/stmt.iter)
   and §8.8 [[stmt.dcl]/2](https://timsong-cpp.github.io/cppwp/n4861/stmt.dcl).
2. At `i = 1`, control leaves the body, ends the iteration-local
   lifetime, executes the increment once, then tests `i = 2`. The
   enclosing loop variable is still live. A translation to `while`
   with a trailing increment inside the body would skip that increment
   on `continue`. Both examples would test 1 again. See §8.7
   [[stmt.jump]/2 and [stmt.cont]/1](https://timsong-cpp.github.io/cppwp/n4861/stmt.jump)
   and §8.6.3 [[stmt.for]/1](https://timsong-cpp.github.io/cppwp/n4861/stmt.for).
3. A taken `return` first obtains the integer result, then leaves the
   nested scopes in reverse construction order, including the scope
   containing `i`. There is no subsequent increment. For example,
   `for_sum(2)` returns 2 in the iteration at index 2. A key equal
   to 1 skips the only candidate 1 in `for_find` and the final result
   is 6. See §8.7.3 [[stmt.return]/1–3](https://timsong-cpp.github.io/cppwp/n4861/stmt.return)
   and §8.7 [[stmt.jump]/2](https://timsong-cpp.github.io/cppwp/n4861/stmt.jump).

## Expressions and effects

* A non-static field selected from the lvalue `key` is an lvalue.
  Reading its integer value requires a conversion. Binding to another
  owner or omitting the load changes the typed input. See §7.6.1.4
  [[expr.ref]/6.2](https://timsong-cpp.github.io/cppwp/n4861/expr.ref)
  and §7.3.1 [[conv.lval]/3](https://timsong-cpp.github.io/cppwp/n4861/conv.lval).
* The comparisons use integer operands. Both operand orders are
  covered. The operands are read-only with no conflicting effects.
  This restricted observation suffices here. It gives no general
  sequentialization principle for unsequenced C++ expressions.
  See §6.9.1 [[intro.execution]/10](https://timsong-cpp.github.io/cppwp/n4861/intro.execution),
  §7.6.9 [[expr.rel]/3](https://timsong-cpp.github.io/cppwp/n4861/expr.rel)
  and §7.6.10 [[expr.eq]/7](https://timsong-cpp.github.io/cppwp/n4861/expr.eq).
* Prefix increment has the corresponding compound assignment
  semantics. For `total += term` the right operand precedes the
  left operand and the destination expression is evaluated once.
  The increment reaches at most 6. The partial sum never exceeds
  `0 + 2 + 3 + 4 + 5 = 14`. Neither the external limit nor the
  search key enters the additions. See §7.6.2.2
  [[expr.pre.incr]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.pre.incr)
  and §7.6.19 [[expr.ass]/1,6](https://timsong-cpp.github.io/cppwp/n4861/expr.ass).

The language cross-check is separate from the proof about the
project machine. The latter relates typed finite prefixes to imported
ones. It does not make the Clang projection verified or prove a
converse reachability or termination statement.
