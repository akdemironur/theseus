# Theseus

Theseus evaluates a growing subset of **C++20 on x86-64 Linux (LP64)**.
Clang resolves names and types. Lean translates the elaborated AST and executes
it using a small-step machine. Verification and import do not run native object
code for your input. The optional `playback --native` runs a trusted regression.
Differential tests build defined programs.

For a CMake project, start with the [installed terminal workflow](docs/Terminal.md).
Select a Clang declaration from `compile_commands.json`, edit its contract and
proof, query a live Lean context and independently replay the named theorem.
See the [JSON reference](docs/TerminalAPI.md), [Boost example](docs/Calendar.md)
and [terminal verification results](verification/terminal/results.md).

## Verify a function in Lean

From the repository root, generate a Lean module from a C++ file and
check it against its source. The second invocation is read-only.

```sh
lake build theseus Theseus.Logic
.lake/build/bin/theseus import examples/reference.cpp /tmp/Reference.lean --name Demo.program --write
.lake/build/bin/theseus import examples/reference.cpp /tmp/Reference.lean --name Demo.program
```

The [Lean importer](Theseus/Frontend/Import.lean) uses the same frontend
as the interpreter. It generates the program definition. Write the
contract and proof in a separate Lean file. Building, running, importing
and checking proofs work without Python. Import uses the Linux
`sha256sum` utility for the source digest and Lake to check the module.

The [program logic tutorial](docs/LogicTutorial.md) checks a C++ reference
function, frames caller resources and links a proof of main. See the
[verification guide](docs/Logic.md) for Iris adequacy, the shared loop
and class clients, RAII and exceptions, the [independent applications](docs/LogicTrial.md)
and the [audit](docs/LogicAudit.md). Use `import Theseus.Logic` on the
proof side. The ordinary `Theseus` import and CLI remain independent of Iris.
See [source-directed proofs](docs/Framework.md) for checked declaration selection,
step-by-step verification and the current support limits.

The [external project tutorial](docs/Tutorial.md) starts in an empty
directory. Verify two callers, repair an incomplete loop invariant and
frame a custom ownership predicate with the public rules.

The [read-only array examples](tests/framework/scalar/README.md) verify
`int lower_bound(const int* data, int size, int key)` and `count_equal`
with the same signature. Both return an integer directly and preserve the
input. A third example puts the pointer between scalar arguments.

Use the [capability index](docs/Capabilities.md) to verify an external application, extend a contract or trace a source feature through its proof rules, linked callers and replay tests.

The [transfer trials](docs/Capabilities.md#transfer-trials) track new
implementations and callers across three framework versions. Read the
[proof costs](docs/FrameworkCosts.md) alongside the results. A checked
client can reuse an implementation that required manual proof.
The [clean reproduction guide](docs/FrameworkAcceptance.md) covers source
generation, kernel replay, all three selections and the opt-in campaigns.

## Verify a library and its callers

The [library index](docs/LibraryVerification.md) links the C++ inputs,
imported terms, public contracts, implementations, clients and tests.
Start with [one header and two callers](docs/LogicTutorial.md). Larger
examples include a [move-only owner](docs/UniqueSteps.md), [MiniVector
rollback](docs/MiniVector.md), [generic algorithms](docs/Generic.md)
and the unchanged [ring-span-lite header](docs/Ring.md). The
[shared FIFO](docs/ConcurrentFIFO.md) reuses the sequential queue
contracts in a two-worker model with scoped locking.

## Try it

Install Lean through Elan and put Clang's C++ driver on PATH. The repository
pins Lean 4.37.1. Clang 22.1.2 was used for the recorded checks. The frontend
looks for `clang++` and versioned names. Set `CLANGXX` to select a driver.

```sh
lake build
.lake/build/bin/theseus examples/return.cpp       # ok 42
.lake/build/bin/theseus examples/reference.cpp    # ok 82
.lake/build/bin/theseus examples/value.cpp        # ok 81
.lake/build/bin/theseus examples/late_write.cpp   # ok 42
.lake/build/bin/theseus --trace examples/default_cells.cpp # first write and empty list
.lake/build/bin/theseus examples/local_identity.cpp # ok 42
.lake/build/bin/theseus examples/self_reference.cpp # ok 42
.lake/build/bin/theseus examples/retained_address.cpp # ok 42
.lake/build/bin/theseus examples/replacement.cpp  # ok 42
.lake/build/bin/theseus examples/placement_retry.cpp # ok 42
.lake/build/bin/theseus examples/placement_default.cpp # ok 42
.lake/build/bin/theseus --all examples/placement_reference.cpp # complete, ok 42
.lake/build/bin/theseus --all examples/class_replacement.cpp  # complete, ok 42
.lake/build/bin/theseus --all examples/class_member_replacement.cpp # complete, ok 42
.lake/build/bin/theseus --all tests/fixtures/lifetime/retry.cpp # complete, ok 123 and ok 1425
.lake/build/bin/theseus examples/deleted_default.cpp  # ok 42
.lake/build/bin/theseus --all examples/class_reference.cpp    # complete, ok 42
.lake/build/bin/theseus --all examples/class_order.cpp        # complete, ok 34 and ok 65
.lake/build/bin/theseus --all examples/tree_order.cpp         # complete, ok 34 and ok 65
.lake/build/bin/theseus examples/class_exception.cpp # ok 42
.lake/build/bin/theseus examples/array_progress.cpp # ok 42
.lake/build/bin/theseus examples/paren_array.cpp  # ok 42
.lake/build/bin/theseus examples/paren_aggregate.cpp # ok 42
.lake/build/bin/theseus examples/recursive_lifetime.cpp # ok 42
.lake/build/bin/theseus examples/selected_lifetime.cpp  # ok 42
.lake/build/bin/theseus examples/raii.cpp         # ok 42
.lake/build/bin/theseus examples/members.cpp      # ok 42
.lake/build/bin/theseus examples/record_array.cpp # ok 42
.lake/build/bin/theseus examples/member_array_cleanup.cpp # ok 42
.lake/build/bin/theseus --all examples/nested_rollback.cpp # complete, ok 42
.lake/build/bin/theseus examples/zero_init.cpp # ok 42
.lake/build/bin/theseus examples/unwind.cpp       # ok 42
.lake/build/bin/theseus examples/inheritance.cpp  # ok 42
.lake/build/bin/theseus examples/dispatch.cpp     # ok 42
.lake/build/bin/theseus examples/floating.cpp     # ok 42
.lake/build/bin/theseus examples/specialization.cpp
.lake/build/bin/theseus examples/constant.cpp
.lake/build/bin/theseus examples/standard_array.cpp
.lake/build/bin/theseus examples/publication.cpp   # fixed observed load, ok 42
.lake/build/bin/theseus examples/interleaving.cpp  # source order, ok 230
.lake/build/bin/theseus --module examples/modules/counter.cppm examples/modules/main.cpp
.lake/build/bin/theseus --trace examples/heap_object.cpp
.lake/build/bin/theseus --trace examples/rollback_reference.cpp  # first destructor uses its reference
.lake/build/bin/theseus --trace examples/empty_rows.cpp   # allocation and deletion, no constructor
.lake/build/bin/theseus --trace examples/heap_prefix.cpp  # n++ precedes both initializers
.lake/build/bin/theseus --allocations examples/empty_rows.cpp
.lake/build/bin/theseus --fuel 1 examples/return.cpp  # fuel, status 4
```

The default limit is 100,000 transitions. Each `--trace` line on stderr names
one executed rule. Standard output reports the program result independently
of the CLI's process status.

`--allocations` reports dynamic storage changes on stderr in a fixed run.
Combine it with `--trace` to see the corresponding rules. Each
`allocation acquire` or `allocation release` line gives the machine block
number, `single` or `array`, and the extent in elements. An
`allocation boundary N` line counts dynamic blocks remaining in the
last live state before a final outcome. A fuel cutoff has no boundary.
The [projection proofs](Theseus/Library/Dynamic/Events.lean) connect
these observations to actual stores. Ownership transfers that retain
the same storage produce no allocation event.

| Output | Status | Meaning |
| --- | ---: | --- |
| `ok N` | 0 | Full signed result of `main`, including implicit zero on fallthrough |
| `unsupported …` | 2 | Input, target choice or resource bound outside the fragment, including a Clang rejection |
| `ub …` | 3 | Undefined behavior detected on the chosen path |
| `fuel` | 4 | The last state is still live. More fuel may suffice. |
| `terminate …` | 5 | An uncaught exception, invalid rethrow, or exception escaping a protected boundary calls for termination. |
| `abort …` | 7 | A checked [linked-header assertion](docs/HeaderImport.md#enabled-assertions) failed. |
| Usage error on stderr | 1 | Malformed CLI arguments |

The default input is one translation unit with parameterless `int main()`.
`--module` accepts [one interface plus an importer](docs/Modules.md).
Clang writes a temporary precompiled interface for type checking.
Try [examples](examples/) for references, recursion, loops, conversions,
pointers, [transparent scalar replacement](examples/replacement.cpp),
[retry after a throwing initializer](examples/placement_retry.cpp),
[placement through a selected reference](examples/placement_reference.cpp),
[explicit destruction and same-type class reconstruction](examples/class_replacement.cpp),
[retry through a surviving class reference](examples/class_reference.cpp),
[recursive member replacement and rollback](examples/class_member_replacement.cpp),
[union member changes](examples/union.cpp), [temporary lifetime extension](examples/selected_lifetime.cpp),
classes, copy and move constructors, RAII, record
arrays, [local matrices](examples/local_matrix.cpp),
[dynamic rows](examples/heap_matrix.cpp), [array-valued members](examples/member_array.cpp),
[row pointers](examples/matrix.cpp), [cleanup across rows](examples/matrix_cleanup.cpp),
[exception identity and rethrow](examples/class_exception.cpp),
repeated and virtual bases, and virtual dispatch.
The subset also includes [floating arithmetic](docs/Float.md), selected
function and class template specializations, constant evaluation, fixed-size library
arrays and [two-thread message passing](docs/Concurrency.md).
[Coverage and exclusions](COVERAGE.md) describe the exact scope. A normal
result does not certify that the source is free of undefined behavior.

## Explore permitted results

The default command follows one specified order. Use `--all` to explore
every modeled order within a budget. For example, the two arguments in
[`pair(i++, i++)`](examples/argument_order.cpp) can be evaluated in either order.

```console
$ .lake/build/bin/theseus --all examples/argument_order.cpp
complete
ok 1
ok 10
$ .lake/build/bin/theseus --all --arity 1 examples/argument_order.cpp
incomplete arity
ok 1
$ .lake/build/bin/theseus --all examples/whole_array_equality.cpp
complete
ok 0
ok 1
$ .lake/build/bin/theseus --all examples/nested_calls.cpp
complete
ok 27
ok 30
ok 54
$ .lake/build/bin/theseus --all examples/order_load.cpp
complete
ok 1
ok 2
$ .lake/build/bin/theseus --all examples/order_fault_left.cpp
complete
ok 42
ub examples/order_fault_left.cpp:8:16: division or remainder by zero
```

In [the last example](examples/nested_calls.cpp), `g` must finish before
`f` in `f(g(i)) + h(i)`. The result 30 records `h` running between them.
Three call stages count toward the arity limit. A conversion between
calls can add a stage. In [the pointer example](examples/argument_conversion.cpp),
`g` returns a reference to a pointer and `f` takes a copy. Running
`h` before or after the copy changes which array element `f` writes.
Use `--all --arity 4` to see all four results.

In [the delayed load](examples/order_load.cpp), another body can change
the object between returning a reference and reading it. Passing the
value through [an identity function](examples/order_load_id.cpp) gives
the same set. In [either order](examples/order_fault_right.cpp) of the
throwing sum, the division can fault before the handler runs. UB is
reachable, so neither division example is a native oracle. See the
[fragment, proofs and limits](docs/Evaluation.md).

[Lifetime tracing](examples/lifetime_trace.cpp) checks the exact sequence
of five events when the second constructor throws. The fixed run returns
42. At 500,000 nodes the search still has pending branches. This is a
witness for the trace, with no exclusion claim. The [generated tests](fuzz/README.md#lifetime-observations)
also distinguish successive generations at one slot.

In [nested rollback](examples/nested_rollback.cpp), the last member
sets a shared integer to 40 and the first adds 2. If the last destructor
[throws during unwinding](tests/nested_rollback_escape.cpp), the machine
terminates before the addition. The [execution proofs](docs/Rollback.md)
identify which lifetime is eligible at each entry and check the exact
history and outcome of four core programs.

A complete report (exit 0) lists each distinct result, including any
`ub`, `terminate`, `abort` or `unsupported` reached by the core. Look at every line
before interpreting the result. A frontend rejection still exits 2.
An incomplete report (exit 6) lists the limits encountered and the
observations reached so far. An absent result then proves nothing.

| Option | Default | What it limits |
| --- | ---: | --- |
| `--fuel N` | 100000 | Transitions per path. A final state at exactly this depth counts. |
| `--nodes N` | 500000 | States visited across the search, including initial and final states |
| `--arity N` | 6 | Movable arguments or stages across call chains. The CLI accepts 0 through 7. |

The [parenthesized aggregate](tests/paren_order.cpp) uses the same
increments in declaration order. Its complete set is just `1` even
at `--arity 0`. The [constructor control](tests/paren_ctor.cpp)
admits both argument orders. See the [C++20 rules and the array defect resolution](DESIGN.md#does-a-parenthesized-aggregate-use-constructor-argument-order).

The last two options require `--all` or `--query`. A call beyond the arity limit
keeps its fixed schedule and marks the search incomplete. `--trace`
and `--allocations` are for single runs. Completeness applies to [the modeled choices](DESIGN.md#how-does-bounded-exploration-work).
It does not establish coverage of every order permitted by the C++ standard.

`--coalesce` selects a [breadth-first search](Theseus/Coalesce.lean)
with `--all` or `--query`. It merges pending jobs at equal depth only
after checking equality of the entire machine state. The result order
and the observations reached before a cutoff can differ from the
default depth-first search. Complete searches agree on the outcome set.
Use this option when repeated choices reach the same continuation, as
in the [ring clients](docs/Ring.md).

## Query a normal result

`--query N` asks about the signed return value of main before any
conversion to a process exit code. It implies `--all` and uses the same
limits. With `--link`, a `model assertion` line also reports evidence
for a failing assertion. The following search has found a witness for 42
but has not yet visited the division-by-zero path.

```console
$ .lake/build/bin/theseus --query 42 --nodes 70 examples/order_fault_left.cpp
incomplete nodes
model normal 42 reachable
model ub inconclusive
model unsupported inconclusive
C++ coverage unassessed
```

At 100 nodes both the ordinary result and UB have witnesses. With the
default limits the search finishes. Querying 43 then reports a model
exclusion alongside reachable UB. No native exclusion follows. A reached
unsupported operation likewise prevents a source-level exclusion. A
frontend rejection gives no model answer. Use `--all` to inspect the
outcomes, including termination and fault sites. See the
[exclusion rules](DESIGN.md#what-does-an-exclusion-mean).

## Verify and reproduce

Lake manages the pinned Iris-Lean dependencies for program logic.
The repository's development checks also use Bash and Python 3.10+.
Fuzzing adds a Rust 1.88+ toolchain, the locked dependencies in [fuzz/](fuzz/),
GNU `timeout`, GCC and Clang. The recorded GCC version was 15.2.0. Set `CXX`
for GCC and `CLANGXX` for Clang. The module and library cases require
matching C++20 headers, thread support and a compiler with C++20 modules.
For floating arithmetic use `-ffp-contract=off` in native comparisons.

```sh
scripts/check.sh                             # build, audit and run regressions
lake env lean tests/Audit.lean               # just the theorem dependencies
lake env lean tests/Choices.lean             # alternative derivations
EPHYRA_SEED=20261218 scripts/check.sh --fuzz # include generator checks and rule counts
```

For a short new campaign or a single replay, use the property name with the
seed and zero-based iteration. A replay can run with zero fresh draws.

```sh
EPHYRA_SEED=8731209 EPHYRA_TESTS=32 cargo test --locked --manifest-path fuzz/Cargo.toml --test differential scalars -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --locked --manifest-path fuzz/Cargo.toml --test differential member_layout -- --exact --nocapture
```

The separate [manual proof campaign](fuzz/README.md#manual-proof-campaign)
checks generated C++ clients against the Iris rules. The
[paired runs](docs/Ephyra.md) and [library checks](docs/LibraryChecks.md)
record the evidence and limits. The opt-in differential suite also
runs the [FIFO scheduler checks](fuzz/Concurrent.md).

[Harness instructions](fuzz/README.md) cover shrinking, replay and aggregating
traces. [DISAGREEMENTS.md](DISAGREEMENTS.md) includes the minimized programs,
the allowed sets and the separate **strict compiler checks**. They cover
GCC prefix increments, lifetime optimization and duplicate row cleanup,
plus Clang module linkage and temporary destruction during initialization.
[D35](DISAGREEMENTS.md#d35--the-hypothetical-copy-of-a-class-exception)
compares syntax-only handling of a deleted copy constructor.
For the recursive initialization property alone, the passing suite adds
`-fno-lifetime-dse` to GCC at `-O2`. Both its generated strict campaign
and a fixed reproducer keep the original flags. Run all thirty-five checks with

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- gcc_pr78734 gcc_zero_lifetime gcc_row_cleanup gcc_row_exact heap_braced_failure clang_module_linkage clang_inplace_cleanup clang_default_member_cleanup exception_copy_requirement named_aggregate_cleanup extended_array_failure clang_prvalue_result gcc_prvalue_conditional gcc_reversed_subscript gcc_zero_offset_temporary paren_default_cleanup paren_omitted_class paren_nested_binding paren_array_binding short_array_before_initializer short_array_rethrow heap_explicit_default heap_omitted_row heap_failed_row array_rollback_order local_temporary_throw member_temporary_throw replacement_temporary_throw --ignored --nocapture --test-threads=1
```

[D26](DISAGREEMENTS.md#d26--clang-destroys-a-temporary-before-initializing-the-scalar)
and [D28](DISAGREEMENTS.md#d28--a-default-member-initializer-destroyed-a-temporary-too-early)
give deterministic replay commands for the two cleanup discrepancies.
[Recursive lifetime extension](examples/recursive_lifetime.cpp) has two
more strict controls for [named destruction order and array failure](DISAGREEMENTS.md#d39--destruction-order-of-a-named-aggregate-and-its-referent).
[Explicit and conditional aggregate results](DISAGREEMENTS.md#d41--same-type-aggregate-prvalues-lost-a-reference-member-lifetime)
give opposite compiler disagreements. [D44 and D45](DISAGREEMENTS.md#d44--a-reversed-array-subscript-followed-by-member-access)
compare subscripting a temporary array with pointer arithmetic and
indirection. The [parenthesized aggregate reductions](DISAGREEMENTS.md#d46--an-omitted-class-element-in-a-parenthesized-aggregate)
cover omitted class elements, cleanup boundaries and braced subobjects.
The [dynamic array reductions](DISAGREEMENTS.md#d50--an-invalid-length-precedes-the-initializer)
check skipped initializers, omitted elements and rollback across rows.
[D54](DISAGREEMENTS.md#d54--an-element-outlives-its-referent-during-rollback)
checks the lifetime of an earlier element's referent during unwinding.
The passing suite lists the strict checks as ignored.
[A throwing argument temporary](DISAGREEMENTS.md#d65--a-temporary-throws-after-construction)
exposes a further disagreement. Theseus destroys a completed member when
the temporary's destructor throws. Both compilers skip that cleanup in the
member case. The local control splits the compilers. The three strict checks
retain the documented C++20 interpretation.

Strict tests keep their independent expected results. The GCC lifetime campaign can agree by chance
depending on stack contents. The fixed reproducer is repeatable here.
The row cleanup campaign can expose an abnormal exit in GCC's optimized
binary. The [minimal example](tests/standalone_unwind.cpp) isolates the
same extra destructor calls with a simple counter.

## What the proofs establish

For [validated core programs](docs/CoreLifetime.md),
[`CoreLife.lifetime_safety`](Theseus/CoreSafety.lean) covers the given
execution prefix and every legal next step under unrestricted evaluation.
It proves ownership and [cleanup order across generations](docs/Ledger.md),
rules out modeled faults and separately proves termination of execution.
In [the translated retry case](docs/FixtureProofs.md), the order of two
increments decides whether a completed member rolls back. At scope exit
both schedules destroy `y` before the new `x`. The CLI explores the model.
Admission to the verified fragment is a separate Lean proof.

For [the single-root fragment](docs/Lifetime.md), a static class table
is enough to prove lifetime safety at every execution prefix. The
[checker](Theseus/LifetimeChecker.lean) and
[class-table theorem](Theseus/LifetimeSafety.lean) cover arbitrary finite
by-value member trees that pass the layout and storage checks. If
`Owner` constructs `A`, then `B` constructs `X` and fails on `Y`,
[the proof](Theseus/LifetimeExamples.lean) gives destructor entries
`X, A`. If `X` throws out of unwinding, execution terminates before
`A`. The result covers both policies. The admitted grammar has no
competing argument schedules.

Every successful `step` implements a rule of the independently defined
[inductive relation](Theseus/Semantics.lean). Every result from
[`run`](Theseus/Run.lean) follows by finitely many such steps. The converse
holds for the fixed evaluation order, with additional theorems for deterministic
and uniquely terminating programs. For [bounded exploration](Theseus/Explore.lean),
every reported result is reachable. A complete search accounts for all
finite outcomes of the unrestricted relation. [DESIGN.md](DESIGN.md) explains the exact
hypotheses, C++20 choices, shared primitives, and trusted frontend and native
build boundary. These are proofs about the specified fragment. They do not
establish full C++ conformance.

See [the roadmap](ROADMAP.md) for the next independent milestones.
