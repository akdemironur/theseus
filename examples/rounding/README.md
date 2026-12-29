# Rounding a 16-bit input after division by 255

At `x = 33023` the first function in [divide.cpp](divide.cpp) returns 129.
The closest integer to `33023 / 255` is 130. The second function adds 128
before extracting the high part and gives 130.

| Formula | Inputs that miss the nearest integer |
| --- | --- |
| `(x + (x >> 8) + 128) >> 8` | Exactly `33023 + 255k` for `0 ≤ k < 128`, each one too low |
| `((x + 128) + ((x + 128) >> 8)) >> 8` | None for `0 ≤ x < 65536` |

The first formula models [Qt 6.10.0's private helper](https://github.com/qt/qtbase/blob/v6.10.0/src/gui/painting/qdrawhelper_p.h#L884-L885).
The [specification](Spec.lean) uses nearest-integer division. There are
no ties because 255 is odd. The 128 exceptions count distinct integer
inputs. Different pixel pairs can produce the same input.

[Proof.lean](Proof.lean) applies the [shift rules](../../Theseus/Framework/IntegralShift.lean)
to the imported function bodies. `Rounding.allInputs` establishes the first
formula on every modeled execution, `Rounding.exactFailures` characterizes
its exceptions and `Rounding.correctedExact` proves the second formula.
`Rounding.result` combines the three and proves that the listed inputs are
distinct. These statements assume the Clang translation and cover only
the two functions shown here. They make no claim about the full graphics
pipeline or native code generation.

Run from the Theseus root with Clang 22 available.

```sh
lake build
python3 -B tests/integral_shift.py
```

The script imports both functions, checks the proof dependencies and
replays them with `leanchecker --fresh`. It also runs a separate native
sweep at `-O0` and `-O2`. Out-of-range shift counts are tested only in Lean.
