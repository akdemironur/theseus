# I tested every input. Theseus still found a bug.

[Interactive article source](../../site/order/index.html) · [The complete C++ file](blur.cpp) · [The sequenced version](sequenced.cpp)

A pixel filter reads three bytes, gives the middle pixel twice the weight and rounds down. The entire input domain fits in a few loops. On macOS arm64, Clang 22.1.4 and GCC 15.2.0 each passed all **16,777,216** inputs at both `-O0` and `-O2`. Each build compiled the test and filter separately with LTO disabled.

```cpp
int next(int*& p) { return *p++; }
// Inside filter, p initially points to the first of three array elements.
return blur(next(p), next(p), next(p));
```

Both forward and reverse evaluation give the middle pixel the right weight. But [C++20 permits other orders](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8). Each argument finishes before the next starts. If the center argument runs first, input `[0,100,200]` can produce `blur(100,0,200)`. That returns 75. The reference returns 100.

## One seed, no labels

Run from the repository root. The first command needs only C++20 compilers. Pass their actual names, e.g. `clang++ g++-15` with Homebrew. The second command requires Python 3, Clang 22 and a [built checkout](../../README.md#build-the-sdk).

```sh
bash examples/order/native.sh clang++ g++
python3 examples/order/check.py --out proof-bundles
```

The second command creates a fresh directory, imports the two C++ files as separate targets and runs three independent Theseus checks. The [entire request](reference.json) is

```json
{"reference":"blur","permutations":[0,100,200]}
```

Here `blur` has two roles. The **original** function applied directly to the input triple defines the specification. Inside `filter`, the editable `blur` receives arguments only **after** the reads. Even replacing every line in this second role cannot meet the specification. One visible call can arise three ways.

| Input row | Evaluation order | Call after the reads | Required answer |
| --- | --- | --- | ---: |
| 100, 0, 200 | left, center, right | blur(100, 0, 200) | 75 |
| 0, 100, 200 | center, left, right | blur(100, 0, 200) | 100 |
| 100, 200, 0 | left, right, center | blur(100, 0, 200) | 125 |

The first two rows already refute every replacement that must be able to produce a common normal response to equal arguments. The caller, signature and [edit contract](../../docs/Repairability.md#what-gets-checked) are fixed. Hidden state, caller inspection and side effects that distinguish the calls are outside that promise. There is no bound on the size of the replacement and no list of allowed integer results.

## What the kernel checks

Each bundle's `Spec.lean` defines `App.Claim`. Its automatically generated `Proof.lean` establishes `App.result`. Every claim includes coverage of the seed's permutations and the reference answer for each in all modeled orders. Inspect the three bundles under the output directory.

| Bundle | Additional result |
| --- | --- |
| `blur/repairability` | A permitted execution returns 75 instead of 100. No admissible body works. An explicit body satisfies the edit contract, so the result is nonvacuous. |
| `blur/requirements` | Exactly two extra bits per call are necessary and sufficient for these six inputs. The encoder sees the input and the visible call. The decoder sees the call and the message. |
| `sequenced/requirements` | The unchanged math now agrees with the reference in every order on the six inputs. Zero extra bits suffice. |

The last two are mathematical channel bounds. No one needs to add bits to the program. Read into three locals in separate statements, then pass their values to `blur`. The native sweep reports zero failures both before and after the change.

The exhaustive run covers byte inputs on four particular builds. The proofs cover all modeled orders for six byte triples, which suffice to refute a universal portability claim. Theseus trusts the Clang translation. It does not verify the emitted machine code or run Lean in the web page.

For a real-library example of a lost distinction at a call boundary, see [the PyTorch double-rounding case](../bfloat/README.md).
