# Returning an answer from a read-only array

[search.cpp](search.cpp) uses ordinary C++ signatures.

```cpp
int lower_bound(const int* data, int size, int key);
int count_equal(const int* data, int size, int key);
```

[LowerBound.lean](LowerBound.lean) specifies the first index whose value is at
least the key using a left-to-right list search. The C++ algorithm is binary
search. On a nondecreasing array, the answer remains in the closed interval
from `lo` through `hi`. The elements still eligible for reading are in
`[lo, hi)`. A match keeps `mid` as a possible answer. This handles duplicates
and returns `size` if every element is smaller. The proof justifies signed
subtraction, division by two, addition and the shrinking width.

[CountEqual.lean](CountEqual.lean) specifies `List.count`. At index `i` the
accumulator is the number of matches in the first `i` elements. The proof
uses no ordering assumption. The prefix count never exceeds `i` and the
number of remaining elements decreases. Both algorithms return zero on an
empty input. Neither takes a query from the array or writes a result there.

## What the theorems cover

Scalar and mutable loops use [the same read rules](../../../Theseus/Framework/RangeRules.lean)
for locals, literals and binary expressions. A [scalar view](../../../Theseus/Framework/ScalarRead.lean)
fixes the store to the caller. A mutable read uses the currently owned slice.
Each supplies its own evidence for an indexed read.

`Demo.LowerBound.correct` and `Demo.CountEqual.correct` prove operational
contracts for the two definitions in the same imported [Program.lean](Program.lean).
They cover any representable `int` key and `0 ≤ size ≤ INT_MAX`. The view
describes exactly `size` live scalar elements starting at the supplied
address. A subrange is allowed. The memory is in runtime mode with a valid
block index, which may be the null block for an empty view. No element or
allocation ticket is needed in that case. The model needs room for six
temporary blocks in binary search or five in counting, including parameters.
Every temporary is retired. The proof preserves **every pre-existing block**,
including cells outside the view.

A finite, silent execution segment reaches the requested continuation with
an in-range `int` result. `Scalar.Contract.order` extends this to any permitted
argument permutation for pure, memory-preserving argument expressions.
[Check.lean](Check.lean) gives the corresponding separation logic calls
`Demo.lowerQuery` and `Demo.countQuery`. The caller lends an exclusive slice
and gets it back unchanged with its frame. The preservation statement
covers the boundaries of the proved segments. It gives no concurrent
sharing permission or observation at arbitrary machine instructions. `lowerEmpty` and `countEmpty` specialize the actual
invocation to null, length zero and an arbitrary key. `exampleMain` witnesses
one execution returning 23 from position 2 and count 3. The universal
proofs do not use this execution.

## One framework, three clients

The common rules were committed at
`f832e0ca34f0819727ceaeb3a945ce3366bc6d2e` before the two application proofs.
The current [framework.sha256](framework.sha256) covers six shared modules.
`ScalarBind` binds a list of pointer and integer arguments. The driver
rebuilds `RangeCall` and `RangeMode` against that same entry rule. `ScalarOrders`
checks indexed permutations and puts values back in declaration order.
`ScalarRead` proves expression, local update, branch and ranked loop rules
over a fixed caller memory. `ScalarCall` handles the trailing return, both
scope exits, calls and the `cpp_scalar_*` tactics. `layoutOf` draws parameter
identifiers from the selected definition and checks the supplied signature.
[First.lean](First.lean) uses [a four-argument function](first.cpp) with
the pointer second and an extra scalar on either side of the range.

The native importer produces program data and the source digest. Lean checks
selection against that data. The common tactics apply proved rules to the
selected body. A human supplied the contracts, invariants, variants and list
and arithmetic lemmas. The repeated query introductions and assembly of the
three read proofs are candidates for a template. They are written out here.
The result relies on the supported Theseus translation and execution model.
The model represents this pointer as `ptr int`. Preservation follows from
the execution rules, independently of the spelling of `const`.

## Reproduce offline

Use the pinned Theseus checkout containing the shared modules, its existing
Lean toolchain and dependencies, and the configured Clang 22 importer.
From the project root, with the dependencies already installed, the build
targets are `lake build theseus Theseus.Framework.RangeMode Theseus.Library.Execution`.
From this example directory run

```sh
bash verify.sh /absolute/path/to/theseus
```

[verify.sh](verify.sh) checks the pins, builds one shared set of modules
in its output directory and compares their hashes before and after each
client. It checks both source translations, eight axiom reports in
[checked.txt](checked.txt), [dependency checks](AuditScalar.lean) and seven
named module acknowledgements.
The output path printed by the script contains the detailed logs.
Each arm imports only the pinned scalar framework and its translated input.
The dependency checks also exclude the other proof and the execution witness.

[changes.sh](changes.sh) tests two one-line edits against keys 7 and 4.
The program encodes the two results as `10 * position + count`. With key 7,
all versions return 23. With key 4 the original returns 11, changing
`hi = mid` to `hi = mid - 1` gives 1, and counting nonmatches gives 15.
Both modified programs must import successfully. Each unchanged proof must
then fail at its own branch with exit status 1. The checker compares
both complete diagnostics with [rejections.sha256](rejections.sha256).
The archive includes the two rejected Lean
diagnostics. Any `sorryAx` shown in those diagnostics belongs to Lean's
recovery after an error and is excluded from every accepted proof.
