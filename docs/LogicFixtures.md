# Program logic inputs and execution witnesses

## Reproducing the inputs

From the repository root run

```sh
lake build theseus Theseus
python3 scripts/logic_fixtures.py
python3 tests/logic_fixtures.py
```

[The importer](../scripts/fixtures.lean) calls `Theseus.loadProgram` on
each source. [The check](../scripts/logic_fixtures.py) runs that importer
twice, alpha-renames opaque Clang declaration IDs per translation unit
and compares the resulting terms. Equal ID tokens get the same name,
starting with `d0` in first-occurrence order. The shared
[normalizer](../scripts/fixtures.py) rejects collisions with existing
normalized names and malformed ID strings. It matches complete quoted
tokens. A location string ending in line and column numbers may contain
`0x` in its filename. These Python scripts maintain the built-in test
fixtures. To import an individual file, use [`theseus import`](LogicTutorial.md#import-and-recheck).
Its [Lean implementation](../Theseus/Frontend/Import.lean) also accepts
translation units with no declaration IDs.

The check compares the generated text with
[Programs.lean](../Theseus/Logic/Programs.lean). It also sends six
`rfl` proofs to Lean that compare the built constants directly with the
fresh printer output after just the ID substitution. These comparisons
bypass all further layout and syntax rewrites. The inputs keep the
source locations, value categories, implicit conversions, mangled names,
field references and exception specifications. For example, the thrown
`y` in `attempt` retains both its `NoOp` xvalue cast and its
`LValueToRValue` conversion.

The link to C++ depends on Clang, the JSON frontend, the Lean printer and
the ID substitution. The kernel checks the resulting equalities and proofs
about the normalized `Program` values. These checks do not verify the
frontend, compiler or ID normalization algorithm. Changes to source positions
or the installed Clang may affect the translation. To intentionally refresh
the constants, run `python3 scripts/logic_fixtures.py --write`, inspect the
diff, then repeat the commands above.

## What the witnesses prove

[Witnesses.lean](../Theseus/Logic/Witnesses.lean) proves each listed
`OutcomeOf` independently in namespace `Theseus.Logic`. All use the
ordinary `Step p .all` relation from `initial p`.

| Lean program | Input | Witness | Outcome |
|---|---|---|---|
| `reference` | [reference.cpp](../examples/reference.cpp) | `reference_witness` | normal 82 |
| `bumpMany` | [bump_many.cpp](../tests/fixtures/logic/bump_many.cpp) | `bumpMany_witness` | normal 42 |
| `bumpManyPrefix` | [bump_many_prefix.cpp](../tests/fixtures/logic/bump_many_prefix.cpp) | `bumpManyPrefix_witness` | normal 42 |
| `counter` | [counter.cpp](../tests/fixtures/logic/counter.cpp) | `counter_witness` | normal 42 |
| `restore` | [restore.cpp](../tests/fixtures/logic/restore.cpp) | `restore_throw_witness` | normal 79 |
| `restore` | same | `restore_return_witness` | normal 83 |
| `orderFault` | [order_fault_right.cpp](../examples/order_fault_right.cpp) | `orderFault_normal` | normal 42 |
| `orderFault` | same | `orderFault_fault` | division or remainder by zero at 8:22 |
| `overflow` | `reference` with the initializer 40 replaced by 2147483647 | `overflow_witness` | signed integer overflow in `bump` at 1:24 |

The overflow test is a core program variant. The theorem
`overflow_same_bump` checks that the first function is unchanged.
Keep both faulting examples model-only. In [Results.lean](../Theseus/Logic/Results.lean),
`orderFault_unsafe` and `overflow_unsafe` use the fault witnesses and
`VerifiedMain.outcome` to rule out any `VerifiedMain`, even if both
postconditions permit every result of their respective kinds.

The [independent applications](LogicTrial.md) use the path importer
and have separate witness modules. Their expected results are 27, 72 and 15.

The fixture witnesses use `decide +kernel` with fuel 250. The default paths
use `initial_sound`. For the other two paths `viaFork_sound` proves the
selected successor is legal using `successors_sound`, then uses `run_sound`
for the suffix. It needs no completeness hypothesis. These witnesses
establish existence only. They cannot establish the exclusion of other
outcomes, destructor counts on all paths or universal termination.

[The CLI regression](../tests/logic_fixtures.py) independently invokes
`theseus --all` on each unmodified source with the original Clang IDs.
It checks for a complete result and the predictions above. No CLI output
is supplied to a proof.

## All orders of the restore call

[RestoreMain.lean](../Theseus/Logic/RestoreMain.lean) checks the source
entry with `RestoreClient.entry_eq`. Its caller proof imports the
`Guard.Attempt` specification independently of the callee proof.
`restore_via` composes the declarations with a
[three-argument rule](../Theseus/Logic/Arguments.lean) that accepts
arbitrary continuations. The rule covers both `Step.call` and
`Step.callOrder`. It uses indexed permutations of the three argument
expressions to identify every position of the reference.

| Argument indices in evaluation order | Formal values after `gather` | Continuation | Result |
|---|---|---|---|
| 012, 102, 120 | x, 0, 1 | `RestoreClient.caught` | 40 + 41 − 2 = 79 |
| 021, 201, 210 | x, 1, 0 | `RestoreClient.returned` | 40 + 41 + 2 = 83 |

The call rule uses `reference_eval` before, between and after the two
increments. The two applications of `increment_eval` leave the same
`caller 2` memory for every order, and `count_after` checks its load.
The [exception rules](../Theseus/Logic/ReturnRules.lean) abandon the
unfinished initialization, release the try scope, copy the exception
into a catch parameter and release the exception on the pending return.
The successful path initializes the reserved slot and returns past
the handler. Both exit expressions use `RestoreClient.calculate`, which checks the
intermediate sum and both final expressions through `Source.Reads.add`
and `Source.Reads.sub` for symbolic inputs. Each operator covers
left-first and right-first evaluation.

The intermediate theorem `restore_main` assumes only `Guard.Attempt`.
Its postcondition records the single `Guard.event` on each path, then
allows exactly the two final states in the table as alternatives.
The event is observed during the call. Both continuations add an empty
word. The independent `OutcomeOf` witnesses supply existence.

## Dependency audit

After building, `lake env lean tests/LogicDependencies.lean` traverses
the checked Lean declarations in the logic modules. It follows types,
proofs, opaque definitions and constructors, including private helpers.
It checks the existing axiom allowlist, isolates the witnesses and combined
results from the universal proofs, and checks that the caller uses
the contract without depending on its body proof. The test rejects
dependencies on the listed search and lifetime-check implementations.
Review is still needed to detect new implementations of those algorithms.
