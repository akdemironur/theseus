# Floating-point values and rounding

The C++20 target uses binary32 for `float` and binary64 for `double`. Each
operation rounds once to its result format, to nearest with ties to even.
Subnormals are retained. The model assumes masked floating exceptions,
no changes to the rounding mode, no excess precision, no fused operations
and no fast-math transformations. Use `-ffp-contract=off` when comparing
operations with GCC and Clang. N4861 [basic.fundamental]/12 permits the
implementation to choose the representation and accuracy. The extra
precision permitted in [expr.pre]/6 is optional.

- [N4861 fundamental types](https://timsong-cpp.github.io/cppwp/n4861/basic.fundamental#12)
- [N4861 expression evaluation](https://timsong-cpp.github.io/cppwp/n4861/expr.pre#6)

## How does an exact value become bits?

`Theseus.FP` uses Lean integers throughout. The format and a natural number
hold the raw bits. `rawBits` rejects patterns wider than the format. A
matching-width unsigned bit cast can preserve every pattern, including a
NaN payload. `parts` separates the sign, biased exponent and fraction.
`classify` distinguishes zeros, subnormals, normals, infinities, quiet NaNs,
signaling NaNs and invalid widths.

| Format | Fraction bits | Exponent bits | Smallest positive subnormal |
| --- | ---: | ---: | ---: |
| binary32 | 23 | 8 | 2⁻¹⁴⁹ |
| binary64 | 52 | 11 | 2⁻¹⁰⁷⁴ |

Every finite magnitude is an integral number of the units in the last
column. Let `H` be two raised to the fraction width, and let `S` be the
number of units in one. For biased exponent zero, the fraction is already
the unit count. For biased exponent `e+1`, the count is
`(H + fraction) × 2^e`. The sign is stored separately, so both zeros survive
decoding.

Addition and subtraction combine signed unit counts exactly. A product
of two counts `x` and `y` has magnitude `x × y / S` in units. Division gives
`x × S / y`. The numerator and denominator remain separate until rounding.
On exact cancellation the result is positive zero, except for the sum of
two negative zeros after the subtraction sign change, if any. Products
and quotients use the exclusive or of operand signs, including on underflow.

For a ratio `n / d` in units, `roundedMagnitude` takes the base-two logarithm
of the integral part and subtracts the fraction width, saturating at zero.
The resulting `e` selects a spacing of `2^e` units. Integer division by
`d × 2^e` gives the lower candidate. `roundEven` compares twice the remainder
with the divisor. It rounds up for a larger remainder and at a tie with an
odd lower candidate. Adding `H × e` to the rounded significand produces
the magnitude bits. A carry crosses into the next exponent automatically,
including at the boundary between subnormals and normals.

## Where do the conversion rules come from?

- Clang parses C++ source literals under
  [lex.fcon](https://timsong-cpp.github.io/cppwp/n4861/lex.fcon#3).
  `ofDecimal` reads the JSON decimal spelling of that already rounded value
  as an exact decimal ratio. It accepts at most 96 bytes and a decimal
  exponent of magnitude at most 500. A spelling such as `3.40282347E+38`
  can lie slightly above the exact binary32 maximum while rounding back to
  that maximum. The parser therefore checks the rounded result. The Clang
  spelling must contain enough digits to recover the original bits.
- `convert` preserves a float's value on promotion and rounds an in-range
  narrowing conversion to nearest, ties to even. See
  [conv.fpprom](https://timsong-cpp.github.io/cppwp/n4861/conv.fpprom)
  and [conv.double](https://timsong-cpp.github.io/cppwp/n4861/conv.double).
- [conv.fpint](https://timsong-cpp.github.io/cppwp/n4861/conv.fpint)
  requires truncation toward zero before checking the destination range.
  For instance, converting `-0.75` to unsigned gives zero. An out-of-range
  truncated value, infinity or NaN gives a UB diagnostic. Integer inputs
  round to nearest, ties to even. All supported LP64 integer inputs are
  within the finite range of both formats.
- Both zeros convert to false under
  [conv.bool](https://timsong-cpp.github.io/cppwp/n4861/conv.bool).
  They compare equal. Infinities order beyond finite numbers. A NaN makes
  the operands unordered, so only `!=` returns true among the six supported
  comparisons. See [expr.eq](https://timsong-cpp.github.io/cppwp/n4861/expr.eq#7)
  and [expr.rel](https://timsong-cpp.github.io/cppwp/n4861/expr.rel#6).
  Floating exception flags are unobservable in the model.
- Either sign of a zero divisor gives UB under
  [expr.mul, paragraph 4](https://timsong-cpp.github.io/cppwp/n4861/expr.mul#4).
  A native infinity or NaN from that expression cannot serve as a defined
  oracle for this C++20 rule.

Finite arithmetic whose exact magnitude exceeds the largest finite result
is unsupported, even if rounding alone would bring it back into range.
The same conservative boundary applies to narrowing beyond the finite
range. Other exclusions include nonfinite binary arithmetic, NaN payload
conversion across formats, `long double`, dynamic floating environments,
library functions and contractions. This avoids assigning a result to
exceptional cases based only on the host machine's behavior. See
[expr.pre, paragraph 4](https://timsong-cpp.github.io/cppwp/n4861/expr.pre#4).

## Checks and proof boundary

Run `lake build Theseus.FloatLaws` followed by `lake env lean tests/float.lean`.
The test file has 110 guards and prints the axioms of ten theorems.

| Theorems in `Theseus.FP` | What they establish |
| --- | --- |
| `pack_parts`, `neg_neg` | Field decomposition and two sign changes preserve the raw bits, including signed zeros and NaNs. |
| `roundEven_exact`, `roundEven_tie`, `roundEven_error`, `roundEven_scale` | Exact integer quotients survive rounding, ties give an even integer, error is at most half a unit for positive divisors, and positive rescaling leaves the result unchanged. |
| `rounded_units`, `encodeUnits_exact`, `ofRatio_exact` | Decoding any finite bit pattern to its exact signed ratio and encoding it again gives the original bits. |
| `toInt_range` | Every successful floating-to-integral result lies within the requested bounds. |

These properties cover the representation and integer rounding primitives.
They do not establish a full IEEE 754 refinement theorem for every operation,
the round-trip fidelity of Clang's JSON output or the correctness of native
code generation.
