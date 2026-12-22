# Checked selector tables at two sizes

The [selector controller](b1_specialize.py) compares direct
interpretation, interpretation with term sharing and a checked table.
It fixes the same `∃ run, Correct name program sites run` for each
three-way comparison. The audit inspects the witness and its rule.
Only the table solution can use `cpp_residual%` in its positive
dependency graph. It must prove the exact specialization equation.
The other two produce the table later for controls.

## Statements and sites

[Residual.transition](../../Theseus/Framework/Residual.lean) covers
another form. An expression statement emits `eval e` followed by `drop`.
The same proof checks the complete one-step successor list and the
transition. Adding the constructor and lowering equation costs 24
tokens in the shared source. The mechanism has no knowledge of the
names of the test functions.

* The two-site table for [erase](../../tests/framework/erase.cpp)
  selects the loop and body. The eight-site version also selects the
  enclosing block, both expression statements, the increment skip,
  and the block and store of `clear_one`.
* The two-site [queue](../../examples/library/queue.hpp) table uses
  the pop guard and refusal block. The eight-site version selects
  four positions each for push and pop, as in the
  [existing table](../../tests/framework/residual/README.md).

All sites have distinct definition, position and path triples.
The theorem covers lookup for every index and the indexed continuation
at each valid site, with arbitrary continuation, stack, store and
postcondition. Boolean rows have proofs for both branches under the
guard evaluation premise. The controls change the first form or remove
the positive continuation at constant table length. The latter changes
the observable successor and invalidates the procedure at each guard.
The number of selected sites does not measure dynamic execution length.

## Focused results

The table reports source tokens of the generated skeleton and table
module, followed by visited nodes and emitted object bytes of the
final application. The pairs put direct interpretation first and the
specialized proof second. Sharing had exactly the direct result on all
these metrics and found no eligible reuse in the short application.

| Input | Rows | Skeleton | Table | Visited | Application bytes |
|---|---:|---:|---:|---:|---:|
| Erase | 2 | 364 | 60 | 59 / 39 | 7,768 / 6,784 |
| Erase | 8 | 487 | 60 | 59 / 39 | 7,768 / 6,784 |
| Queue | 2 | 446 | 64 | 67 / 47 | 7,928 / 6,944 |
| Queue | 8 | 438 | 64 | 67 / 47 | 7,928 / 6,944 |

The eight-site Queue expression uses an existing constant directly.
The smaller table needs an additional slice expression. The measured
application takes 56 / 57 tokens on erase and 60 / 61 on Queue.
Constant size at the use site leaves table construction, prerequisite
modules and controls to be counted separately. The controller charges
all six projected modules per slot, their inputs and the raw translation.
There is no end-to-end speed conclusion here.

Twelve isolated applications and their consumers passed named kernel
checks on 72 generated modules with 141 axiom reports. The shared
lowering and its elaborator passed separate named checks. The initial
support list included an unused link. The first isolated search path
also misplaced the test modules. The first control needed an explicit
argument to `List.length_map` and the trace reader initially expected
different parentheses in the declaration name. The retained input
and its controls were checked with the corrected reader. Erase uses
a prepared native translation. Remaining dependencies were prepared
objects. These are development checks.

## Reproduction

From the project root run
`python3 -IB -Werror verification/deterministic/test_b1_specialize.py -v`
for the process-free checks. Use `b1_specialize.runner` with the
[shared procedure](b1_projection.md#scope-and-reproduction) for the
proof sources and reports. Supply the current lowering and elaborator.
The ordered stages are `SpecialSkeleton` and `SpecialPlan`, followed
by `SpecialTable` before `SpecialInput` only for the specialized route.
The other routes exchange these two stages. Finish with
`SpecialReject` and `SpecialAudit`. Both the positive subset and the
complete dependency graph are reported. The three matrix charge
groups overlap the file totals and must never be added again.
