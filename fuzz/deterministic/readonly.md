# Generated calls to read-only integer queries

[readonly_property.py](readonly_property.py) is an opt-in development
property. It uses the locked Ephyra [search triple generator](../examples/proofs.rs)
with a separate interpretation, `read-only-v1`. It adds no dependency
to `cpp_readonly`. Use the [six fixed proofs](../../tests/framework/scalar-auto/README.md)
to learn the command.

## One draw

From the built project root, use the pinned Lean toolchain, local Clang 22,
GCC and existing Cargo dependencies. Build the example with
`cargo build --manifest-path fuzz/Cargo.toml --example proofs --offline --locked`
if necessary. Set `support` and `audit` to trusted object directories.
The first contains `Theseus/Framework/ScalarInfer.olean`, the remaining
scalar modules, `RangeReads`, `RangeLocals` and their dependencies. The
second contains `tests/framework/{KernelDeps,AuditModules,AuditParts}.olean`.
The directory printed by `verify-auto.sh` can serve as both if the project
build includes `Theseus.Framework.RangeReads`. Keep that build available.
Use a new external output directory for each draw.

```sh
python3 -IB -W error fuzz/deterministic/test_readonly_cases.py -v
python3 -IB fuzz/deterministic/readonly_property.py "$out" \
  --support "$support" --audit "$audit" --seed 8731209 --index 5
```

The [renderer](readonly_cases.py) accepts `(s, p, q)` with
`0 ≤ s < 8`, `0 ≤ p < 256` and `0 ≤ q < 125`. The shape selects a
comparison, branch order and parameter order. The four base-four digits
of `p`, least significant first, give the initialized cells. Sort for
shapes 4 through 7. The three base-five digits of `q`, least significant
first, give the key, prefix length and function name suffix. This yields
a real four-element array even when the selected prefix is empty.

The oracle uses a histogram of the prefix. For counting, add the bin
for the key or the bins below it. For a sorted cut, sum the bins before
the threshold. A separate test checks all 256,000 inputs by directly
counting or finding the first match. The generator checks diversity
over 32 draws, fixed edges and a synthetic shrink of the largest cell
encoding. Shrinking preserves the shape, selector and whether the result
is zero. The simulated extra unit of result remains wrong for every
retained input. This tests the input reduction rule only. There is no
claim to have minimized a failing Lean proof.

## What is checked

The only native executions are of the generated, unmodified C++ programs.
The array remains live, each read is below the selected length, both
half-interval updates stay in range and the largest count or index is
four. The comparison operands and call arguments are pure. All arithmetic
fits signed `int` and the return value fits an exit byte.

The property pins a copy of each executable, imports `case.cpp` and
checks the translation in place. It requires the fixed answer and the
singleton complete result with fuel 2,000 and 500,000 nodes. Only a node
cutoff with no extra result permits a separate `--coalesce` attempt at
the same bounds. In that case the original search stays incomplete.
GCC and Clang must each produce the predicted answer in C++20 at
`-O0` and `-O2`.

Lean checks seven modules with separate output directories. The caller
sees the public specification, the translated program and the common
[return rule](ScalarReturn.lean). It checks the actual array declaration,
decay, qualification cast, operands, result and cleanup. A split frames
the unused suffix, and a join restores the array. The body sees the
program and inference framework. It must derive `correct` without the
caller or its public theorem. The link ascribes the generated theorem
to the independently constructed `Public` interface and applies the
caller. Only the audit receives the numerical prediction.

Changing the key used by the caller proof must fail at argument evaluation.
Changing the requested result must fail at both prefix alternatives or
the ordered partition. Neither rejection may produce an object. The
audit follows declaration bodies and types, including opaque and generated
parts. It checks four axiom lists and excludes evaluation witnesses and
the earlier fixed examples. The final kernel check must name exactly seven
modules. The output `record.json` includes the selection, oracle, commands,
failure details, search paths, hashes and elapsed times. The working build,
local tools and generator are trusted inputs.

## Public observations

Use `--boundary N` in place of `--index N` for a fixed case. The two
draws below are the first nonempty strict prefixes in their families
for seed 8731209. The other six cases cover the remaining shapes.
The order column lists array, length and key as A, N and K.

| Shape | Selection | Query | Order | Length | Key | Return | Complete search |
|---:|---|---|---|---:|---:|---:|---|
| 0 | boundary 0 | count equal | ANK | 0 | 0 | 0 | depth first |
| 1 | boundary 1 | count below | KAN | 4 | 4 | 4 | depth first |
| 2 | boundary 2 | count equal | NKA | 4 | 0 | 4 | depth first |
| 3 | draw 5 | count below | NAK | 3 | 4 | 3 | depth first |
| 4 | boundary 4 | first at least | KNA | 4 | 0 | 0 | coalesced |
| 5 | boundary 5 | first greater | AKN | 4 | 3 | 4 | coalesced |
| 6 | boundary 6 | first at least | NKA | 4 | 1 | 0 | coalesced |
| 7 | draw 0 | first greater | KAN | 3 | 3 | 3 | coalesced |

All eight links passed, with 32 matching native observations, 16 negative
modules and 56 named kernel acknowledgements. Each partition reached
the depth-first node limit. The first scan exposed two valid rejection
messages where the driver expected one. The reader now requires both
case labels. The accepted scan draw preceded the addition of the
coalesced path, which only the partition cases used. These public
development observations provide no independent transfer score.
