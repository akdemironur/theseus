# Two readers and two simulation proofs

The [driver](b1_for.py) and [source projections](b1_lowercuts.py)
compare four routes on each function in
[loops.hpp](../../tests/framework/lowering/loops.hpp).
The parser reads a Clang dump independently of the Theseus translation.
It shares the reviewed typed constructor definitions with the projection
producer. The semantic machines share scalar and memory operations.
Neither Clang correctness nor full C++20 equivalence follows.

## Binding

The native selection and the typed reader each establish declaration
lookup and evidence for the initializer, guard conversion, increment
and operand. The audit separates dependencies of their verdicts.
Changing an operand owner preserves emitted syntax and must invalidate
the binding. Controls also change position, drop a load cast and change
an included field or its layout. The parser rejects replacing the
continue statement with a break at the exact node for each function.

## Simulation

The direct proof reduces the selected body. The certificate route checks
both declaration reads. Each proves the same invocation result with an
evaluated integer or address, flat caller memory, a single actual and
no residual stack or continuation. Finite prefixes, including entry
faults, transfer from reference to imported steps with equal length
and empty ledger. Safety and partial posts transfer back. Source progress
under either choice of order is a separate root. This comparison does
not measure the converse direction of [the wider proof](../../tests/framework/lowering/README.md).

The positive route is checked before downstream rejection tests.
For the concrete continue path the proof follows the induction cell
through scope exit. The real increment retests with two. Appending
the increment inside the body retests with one. Other controls omit
an operand order, flatten a scope, omit the increment, run it after
a return or hide a fault. Audit checks must detect dependence on the
imported program at a deliberately misclassified reference root.

## Development results

| Route | Sum input | Find input | Sum all sources | Find all sources | Modules per site | Reports across sites |
|---|---:|---:|---:|---:|---:|---:|
| Selection | 940 | 1001 | 338244 | 338511 | 3 | 14 |
| Typed reader | 867 | 928 | 338162 | 338429 | 3 | 14 |
| Direct | 935 | 996 | 347694 | 348393 | 4 | 40 |
| Certificate | 1256 | 1327 | 347959 | 348668 | 4 | 40 |

Input counts lexical tokens in `OrderRoute`. All sources include the
generated and original code, support, controls and audit in each scope.
The typed reader saves 73 input tokens at both sites. Certificate
construction increases this cost by 321 and 331. The counts do not
estimate the work a client saves through reuse.

Eight development projections passed their named kernel checks on 28
modules. Each used existing public dependencies. A separate projection
of the same two functions reproduced both translated sources and the
binding table and passed the four parser mutations. Its runner must
find the pinned Lake executable because the importer checks its result
through Lake. The checked Clang emits a pragma-once warning on the
header used as the main file. The reader matches that exact diagnostic
and rejects other output. These checks supply no timing or acceptance
credit for an entire owner.

From the project root, with `out` an unused external path, run

```sh
python3 -IB -W error verification/deterministic/test_b1_for.py -v
python3 -IB tests/framework/lowering/project.py "$out"
```

The five reader tests use synthetic events. The second command performs
the real source projection. Each [binding](b1_binding.py) or
[lowering](b1_lowering.py) slot has a separate output and receipt.
The supervisor charges one projection followed by the inner role checks,
including replay. Nested importer times are included only once.
