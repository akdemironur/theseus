# Can 8-bit alpha blending be associative?

[Interactive article](../../site/alpha/index.html) · [C++ input](over.cpp) · [Search request](grouping.json) · [Lean model](../../Theseus/Grouping/Model.lean) · [Proof](../../Theseus/Grouping/Certificate.lean)

Take a stack of identical layers with alpha 3/255. Store one byte after each
merge. Let a fixed lookup table choose floor or ceiling independently for
every ordered pair of input bytes. Can we make the opacity independent of
where we put parentheses?

Theseus finds a rule that works through 26 layers. All 4,861,946,401,452
groupings of 26 layers agree. **No rule works through 27.** As a consequence,
no such table is associative on all byte triples.

## What is being rounded?

For normalized alpha, [source-over](https://www.w3.org/TR/compositing-1/#simplealphacompositing)
combines two layers as `1 − (1 − a)(1 − b)`. Exact multiplication makes
[grouping](https://www.w3.org/TR/compositing-1/#groupinvariance) immaterial.
In byte units we divide the following C++ result by 255.

```cpp
unsigned over(unsigned a, unsigned b) {
    return a * 255u + (255u - a) * b;
}
```

At every merge either neighbor of the exact fraction is legal. When the
fraction is integral it determines a unique output. The C++ cross-check
counts 63,540 nonintegral ordered pairs out of 65,536. There are therefore
2^63540 different tables, with no symmetry or monotonicity requirement.

Rounding to nearest already fails at eight layers. A final split of 1 + 7
gives 24, while 4 + 4 gives 23. That tells us about a single table.

## What survives?

Suppose all groupings yield one common byte h[k] for each length k through n.
To extend this sequence to length n+1, intersect the allowed outputs of
every split into two shorter groups. Every successful table must survive
this step. Theseus proves that statement by induction and checks that the
list is empty at 27. The independent C++ program finds only two surviving
output sequences through 26. Many different tables realize each sequence.

| Last byte at 26 | First split at 27 | Allowed | Second split at 27 | Allowed |
|---|---|---|---|---|
| 55 | 1 + 26 → (3, 55) | 57, 58 | 9 + 18 → (20, 39) | 55, 56 |
| 69 | 8 + 19 → (24, 53) | 72, 73 | 9 + 18 → (26, 50) | 70, 71 |

Each row asks for a byte in two disjoint sets. One obstruction to grouping
identical layers rules out a globally associative operation. To see why,
repeatedly apply associativity to move the root split of any grouped stack
by one layer. The general lemma `powers` formalizes this argument.

## What Theseus checks

The analysis receives only a selected C++ function and
`{"seed":3,"scale":255,"limit":40}`. The two cutoffs and a working sequence
are computed by the tool. No example-specific Lean file is an input.

- Theseus derives a candidate formula from the imported C++ body and
  proves its result for symbolic operands across the modeled execution
  orders. The public statement refers to executions of the translation.
- The positive proof checks one fixed function at every reachable pair
  for every ordered split through 26. Unused cells can round to nearest.
  The native check and the [browser](../../site/alpha/alpha.js) construct
  full 65,536-byte tables. Cell (a,b) is stored at byte offset 256*a+b.
- The negative proof even allows the same pair to behave differently at
  different lengths. Exhausting this larger search excludes every fixed
  table. The generated claim also excludes a legal associative operator
  on the full domain. Lean replays the proof in an empty kernel.
- Counts of trees, tables and surviving sequences are explanatory numbers.
  [native.cpp](native.cpp) computes them independently. The theorem states
  the cutoff and impossibility of associativity.

“Through 27” requires agreement at each stack size from 1 to 27. The goal
places no bound on accumulated error beyond the local rounding condition.
The result covers the alpha channel. Additional state, higher precision,
and delaying rounding to the end change the question. The W3C formula
motivates the example. The one-byte restriction is our experiment.

## Reproduce

From the repository root with the [build prerequisites](../../README.md)
installed, run

```sh
lake build
python3 -B examples/alpha/check.py --out alpha-run
```

Choose an unused output directory. Set `CXX` to the path of Clang 22 if
needed. The script builds the independent C++ check, imports the function
in a fresh project, and runs

```sh
theseus grouping --target alpha --request grouping.json --out answer
```

The last command runs inside the generated project. Inspect
`alpha-run/answer/Spec.lean` and `alpha-run/answer/Proof.lean`. The
printed lock allows a second run of `theseus trust --bundle answer
--expect-lock DIGEST` from that project.

To run just the numerical cross-check from this directory, use

```sh
c++ -std=c++20 -O2 over.cpp native.cpp -o check
./check
```

## Use another operation

`grouping` accepts a single unsigned return expression over two unsigned
32-bit inputs, integer constants, addition, subtraction and multiplication.
The returned numerator uses C++ unsigned semantics. Scale sets the divisor
and the maximum output code. Seed is the repeated leaf value. Limit caps
the number of leaves. The search supports arbitrary ordered input pairs.
It reports `unknown` if it cannot certify a sharp boundary, including when
the limit is too small. A timeout or rejected proof is inconclusive.

The browser independently runs the arithmetic for seeds 2, 3 and 4.
Run `node tests/alpha.cjs` at the repository root to check every entry in
all seven downloadable tables and every split up to their respective limits.
