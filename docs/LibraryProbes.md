# Library inputs and baseline probes

The five [programs](../examples/library) have one expected result each on
the x86-64 Linux LP64 profile. The table records measurements using the
frontend at `d6a2bdd` and GCC 15.2.0 and Clang 22.1.2, both at `-std=c++20`
with `-O0` and `-O2`. These are source probes. They provide no proof of
safety or universal behavior.

| Source | Independent expectation | Native result in all four builds | Baseline `theseus import` |
| --- | --- | ---: | --- |
| [reverse.cpp](../examples/library/reverse.cpp) | Reverse the middle three cells twice, retaining both neighbors and returning the separate local | 42 | Read/write and read-only pass |
| [queue_a.cpp](../examples/library/queue_a.cpp) | Empty failures preserve the output, full push fails, wraparound drains 20, 30, 40 and size is zero | 0 | Include restriction |
| [queue_b.cpp](../examples/library/queue_b.cpp) | The second item remains oldest after removing 10 and reusing its slot | 20 | Include restriction |
| [window.cpp](../examples/library/window.cpp) | Retain the last three samples, drain in order and return the first | 20 | Include restriction |
| [weighted.cpp](../examples/library/weighted.cpp) | The window is 3, 4, 5, 6 so the weighted sum is 3 + 8 + 15 + 24 | 50 | Include restriction |

The [borrowed queue](../examples/library/queue.hpp) uses an exclusive live
buffer of capacity `1 ≤ n ≤ 2^30`, with disjoint output. On a successful
push both head and count are below capacity, so the sum fits signed
32-bit arithmetic. On a successful pop the head plus one is at most
capacity. No caller copies a queue. The reverse example uses nonnegative
lengths, a subrange within the array and an exclusive borrow. Its loop
tests `i < n - 1` before decrementing the right boundary. The two
subscripts in the swap are distinct. Both ring clients have positive
capacity, initialized backing storage, separate push arguments and no
mutation during traversal. The window client only reads or removes
elements from a nonempty ring.

## Reproduce

The [header](../third_party/ring-span-lite/include/nonstd/ring_span.hpp)
and [Boost license](../third_party/ring-span-lite/LICENSE.txt) are the
unchanged files from [ring-span-lite v0.7.0](https://github.com/nonstd-lite/ring-span-lite/tree/b56600428d882f90e891bc15e0676d6c62f79a2d)
by Arthur O'Dwyer and Martin Moene. The [digests](../third_party/ring-span-lite/SHA256SUMS)
cover both files. No fetch is needed. Run from the repository root.

```sh
(cd third_party/ring-span-lite && sha256sum -c SHA256SUMS)
lake build theseus
python3 tests/library_probes.py
GXX=g++ CLANGXX=clang++-22 python3 tests/library_probes.py --native
```

The first test repeats the pin check, rejects a one-line edit in an isolated
copy and runs both import modes and fixed execution on the reverse program.
The optional native test checks the C++ profile with each compiler and
rejects an isolated `-DNDEBUG` configuration. These controls check the
inputs to the probes. Importer freshness requires a separate check.
Clang warns about an ignored reference qualifier in the unused const
subscript at header line 993.

To reproduce the historical importer measurements with a baseline CLI and
the new inputs, use a separate output file per probe. The baseline lacks
an include root option. Without `CPLUS_INCLUDE_PATH` Clang cannot locate
the upstream header.

```sh
dir=$(mktemp -d)
export CPLUS_INCLUDE_PATH="$PWD/third_party/ring-span-lite/include"
for source in queue.hpp queue_a.cpp queue_b.cpp window.cpp weighted.cpp reverse.cpp; do
  .lake/build/bin/theseus import "examples/library/$source" "$dir/$source.lean" --name Probe.test --write
done
.lake/build/bin/theseus --all examples/library/reverse.cpp
```

The header alone failed with `missing definition of main`. For all four
including clients, the first unsupported construct was the include at
line 1, with `expected only <array>, <atomic>, <thread> or <new> includes before main`.
These importer diagnostics have status 1. Reverse fixed execution returned
`ok 42`. Exploration found 42 but reported `incomplete nodes` with status 6
at both 500,000 and 10,000,000 nodes. It cannot exclude other results.

## Selected upstream declarations

To inspect Clang's selected declarations, layout and include tree, use
the pinned include directory. The AST includes unused overloads and
unrelated declarations. Inspect instantiated definitions marked `used`
and their call sites.

```sh
for source in window weighted; do
  clang++-22 -std=c++20 -Ithird_party/ring-span-lite/include -fsyntax-only \
    -Xclang -ast-dump -Xclang -ast-dump-filter=nonstd::ring_span_lite \
    "examples/library/$source.cpp"
  clang++-22 -std=c++20 -Ithird_party/ring-span-lite/include -fsyntax-only \
    -H -Xclang -fdump-record-layouts "examples/library/$source.cpp"
done
```

Both use the `nonstd` re-export of
`nonstd::ring_span_lite::ring_span<int, default_popper<int>, false>`.
The iterator is `detail::ring_iterator` for that same specialization
and `false` constness. The following inventory is based on the Clang
22.1.2 elaboration and header bodies.

| Calls | Definitions needed |
| --- | --- |
| Both constructions | `ring_span<int*>` constructor at line 499, default popper argument and trivial move to the member. The enabled assertion short-circuits on `!CapacityIsPowerOf2`. Clang also instantiates `detail::is_power_of_2<unsigned long>`. |
| Both pushes | The constrained `push_back` overload for `int&&` at line 729 in window, `const int&` at line 716 in weighted. Both call `full`, `increment_front_and_back_` or `increment_back_`, then `back_`. |
| Shared indexing | One-argument `normalize_` dispatches to the `std11::false_type` overload at line 831 using remainder, even for capacity four. |
| Both iterator paths | Non-const `begin`, `end`, `size`, iterator constructor at line 1094 taking an index and owner, `operator*` and non-const `at_`. |
| Window only | `empty`, `capacity`, `front` via `*begin()`, `back` via prefix `operator--` on `end()`, `pop_front` with its nonempty assertion, `front_`, `increment_front_` and `default_popper<int>::operator()(int&)`. |
| Weighted only | `operator!=<false>`, `operator==<false>` with the same-owner assertion, and prefix `operator++`. |

The upstream header directly includes `<cassert>`, `<iterator>` and
`<utility>`. These supply assertions, iterator types, the standard traits
used in overload selection and exception specifications, and `std::move`.
Clang resolves the types and selects the overloads. The intended model
must still justify the assertions, temporaries, references, value
categories and integer operations. The pin alone does not identify the
installed system headers.

Clang reports size 32 and alignment 8 for the span. The data pointer,
size, capacity and front index have offsets 0, 8, 16 and 24. The empty
`[[no_unique_address]]` popper has offset 0 and a separate identity from
the data member. The iterator has size 16, alignment 8 and offsets 0
and 8 for index and owner. No other specialization, custom popper,
owning container, power-of-two dispatch, const iterator or tweak header
is part of the probe.
