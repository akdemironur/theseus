# Development checks

| Build | Contents |
|---|---|
| `(cd core && lake build)` | The C++ execution model with the pinned Lean toolchain |
| `lake build` | The native CLI and the import closure of `Theseus.SDK` |
| `lake build Theseus.ModelLaws` | Additional theorems about the execution model |
| `lake build theseus Theseus` | The CLI and every Theseus module, including applications, generated inputs, research proofs and witnesses |

The installer follows the SDK's compiled imports even after a full build.
The [ring observer rules](../Theseus/Library/Ring/Observers.lean) are part
of the SDK. The [four proofs for the pinned header](../Theseus/Library/Ring/LinkedObservers.lean)
and their translated program belong to the full build.
The SDK also includes [kernel reflexivity](../Theseus/KernelEq.lean) for
`lifetime_eq`. Both activation and construction proofs use this tactic.
The lifetime validator, ledger and ownership checks stay in the full build.
Import `Theseus.CoreValidator` explicitly in research proofs that use
`lifetime_block` or the region rules.

Run `python3 tests/shared_inputs.py` after the default build to exercise a
fresh translation of the queue, MiniVector, RefArray and their clients.
The test works in a temporary directory and checks that a changed prefix,
a different layout and stale shared data are rejected.

Run these commands from the repository root. After [installing the SDK](../README.md#build-the-sdk)
keep the `sdk` variable in the same shell, or set it to the absolute path
of the installation.

```bash
bash tests/terminal/installed.sh "$sdk"
```

To test both installation profiles, also run

```bash
lake build Theseus.ModelLaws
extended=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$extended" --with-model-laws
bash tests/terminal/installed.sh "$extended" --with-model-laws
```

This test builds an application in a temporary directory, restricts
`PATH`, checks a session and replays a proof. The
[terminal test commands](../verification/terminal/results.md) also exercise
the JSON protocol, compilation databases, interactive proof steps, task
composition and contract checks.

## Proof interfaces

After the full build, run the [interface](ProofInterfaces.md) checks
from the repository root. Use Clang 22 and the same environment as the
terminal tests. Avoid concurrent changes to the installed proof objects
during a trust audit.

```bash
python3 -B tests/interface/replay.py
python3 -B tests/interface/check.py
```

The first command replays the decision and machine proofs and retranslates
the Stamp and Dutch Flag tasks. Both original final proofs are used unchanged.
The second constructs two fresh C++ projects and checks the four result
classes, certificate replay, source and rule drift, and the semantic audit.

To also check the streaming UTF-8 bound and the two-way transfer theorem,
pass `--utf8 DIR` to the first command. Supply a scalar verification directory
containing `Imported.lean`, `Spec.lean`, `Lemmas.lean` and `Proof.lean` with
the `App.ValidUtf8` grammar and `App.Claim` used by the simdutf scalar study.
That optional replay starts at the existing translation. The external
project and its C++ dependencies are not part of this checkout.

## Check the semantic boundary

Start in a clean checkout. The default inventory checks the two public
roots before extra tests or research targets populate the build directory.

```bash
(cd core && lake build)
python3 -B tests/boundary.py core
lake build
python3 -B tests/boundary.py default
lake env lean -DwarningAsError=true tests/Behavior.lean
sdk=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$sdk"
python3 -B tests/boundary.py installed "$sdk"
python3 -B tests/terminal/search_locks.py "$sdk"
python3 -B tests/terminal/trust.py "$sdk/bin/theseus"
```

The first check pins the sorted SHA-256 inventory of the model sources,
standalone package files, toolchain and independent checker. Review any
change to those inputs separately from routine manifest updates. The
installed check compares the model digest with the standalone build on
the same toolchain and checks the installed objects against `Theseus.SDK`.

The search test pins the translated body, symbol and spec for `lower_bound`
and `count_equal`. The full lock includes local build paths and compiler
evidence. The CLI and a separate Lean process replay the same full digest
for each build. The test locks are regression evidence. For user projects
obtain the approved digest from the reviewer.

`tests/Behavior.lean` checks the segment bridge, early faults and transition
observations. The trust regression rejects stale inputs, a sibling overload,
a changed statement, an extra axiom, a missing task dependency, a fixed-only
policy and an unrelated theorem. It also checks that importing the scalar
scheduler leaves the claim semantic while using it selects the library profile.

After a full `lake build theseus Theseus`, run both dependency audits and the ledger regression.

```bash
lake env lean tests/LogicDependencies.lean
lake env lean tests/LifetimeDependencies.lean
lake env lean -DwarningAsError=true tests/LedgerCall.lean
```

The two audits use [ProofAudit](../Theseus/ProofAudit.lean) to follow types, opaque
bodies and constructors and check the axiom policy. The logic audit also
checks import boundaries and the proof of `To.sound`. The installed replay
checker runs independently of these development tests.

The two search clients share [array and descriptor storage](../Theseus/Library/Search/ClientStorage.lean).
Each client proves its own calls and collects its own tickets. Both growth
proofs use [the same retirement rule](../Theseus/Library/Mini/ParameterFrame.lean)
after establishing the three parameter slots from their respective syntax.
The import checks keep these rules independent of both clients, the growth
implementations and the corresponding witnesses.

## Run the regression suite

Lake manages the pinned Iris-Lean dependencies for program logic.
The development scripts use Bash and Python. The recorded
[toolchain](LibraryReproduction.md#build-from-committed-sources) used Python 3.14.4.
Fuzzing adds a Rust 1.88+ toolchain, the locked dependencies in [fuzz/](../fuzz/),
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

## Test generated programs with Ephyra

For a short new campaign or a single replay, use the property name with the
seed and zero-based iteration. A replay can run with zero fresh draws.

```sh
EPHYRA_SEED=8731209 EPHYRA_TESTS=32 cargo test --locked --manifest-path \
  fuzz/Cargo.toml --test differential scalars -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --locked --manifest-path \
  fuzz/Cargo.toml --test differential member_layout -- --exact --nocapture
```

The separate [manual proof campaign](../fuzz/README.md#manual-proof-campaign)
checks generated C++ clients against the Iris rules. The
[paired runs](Ephyra.md) and [library checks](LibraryChecks.md)
record the evidence and limits. The opt-in differential suite also
runs the [FIFO scheduler checks](../fuzz/Concurrent.md).

## Investigate compiler disagreements

[Harness instructions](../fuzz/README.md) cover shrinking, replay and aggregating
traces. [DISAGREEMENTS.md](../DISAGREEMENTS.md) includes the minimized programs,
the allowed sets and the separate **strict compiler checks**. They cover
GCC prefix increments, lifetime optimization and duplicate row cleanup,
plus Clang module linkage and temporary destruction during initialization.
[D35](../DISAGREEMENTS.md#d35--the-hypothetical-copy-of-a-class-exception)
compares syntax-only handling of a deleted copy constructor.
For the recursive initialization property alone, the passing suite adds
`-fno-lifetime-dse` to GCC at `-O2`. Both its generated strict campaign
and a fixed reproducer keep the original flags. Run the strict checks with

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- \
  gcc_pr78734 gcc_zero_lifetime gcc_row_cleanup gcc_row_exact \
  heap_braced_failure clang_module_linkage clang_inplace_cleanup \
  clang_default_member_cleanup exception_copy_requirement \
  named_aggregate_cleanup extended_array_failure clang_prvalue_result \
  gcc_prvalue_conditional gcc_reversed_subscript gcc_zero_offset_temporary \
  paren_default_cleanup paren_omitted_class paren_nested_binding \
  paren_array_binding short_array_before_initializer short_array_rethrow \
  heap_explicit_default heap_omitted_row heap_failed_row array_rollback_order \
  local_temporary_throw member_temporary_throw replacement_temporary_throw \
  --ignored --nocapture --test-threads=1
```

[D26](../DISAGREEMENTS.md#d26--clang-destroys-a-temporary-before-initializing-the-scalar)
and [D28](../DISAGREEMENTS.md#d28--a-default-member-initializer-destroyed-a-temporary-too-early)
give deterministic replay commands for the two cleanup discrepancies.
[Recursive lifetime extension](../examples/recursive_lifetime.cpp) has two
more strict controls for [named destruction order and array failure](../DISAGREEMENTS.md#d39--destruction-order-of-a-named-aggregate-and-its-referent).
[Explicit and conditional aggregate results](../DISAGREEMENTS.md#d41--same-type-aggregate-prvalues-lost-a-reference-member-lifetime)
give opposite compiler disagreements. [D44 and D45](../DISAGREEMENTS.md#d44--a-reversed-array-subscript-followed-by-member-access)
compare subscripting a temporary array with pointer arithmetic and
indirection. The [parenthesized aggregate reductions](../DISAGREEMENTS.md#d46--an-omitted-class-element-in-a-parenthesized-aggregate)
cover omitted class elements, cleanup boundaries and braced subobjects.
The [dynamic array reductions](../DISAGREEMENTS.md#d50--an-invalid-length-precedes-the-initializer)
check skipped initializers, omitted elements and rollback across rows.
[D54](../DISAGREEMENTS.md#d54--an-element-outlives-its-referent-during-rollback)
checks the lifetime of an earlier element's referent during unwinding.
The passing suite lists the strict checks as ignored.
[A throwing argument temporary](../DISAGREEMENTS.md#d65--a-temporary-throws-after-construction)
exposes a further disagreement. Theseus destroys a completed member when
the temporary's destructor throws. Both compilers skip that cleanup in the
member case. The local control splits the compilers. The three strict checks
retain the documented C++20 interpretation.

Strict tests keep their independent expected results. The GCC lifetime
campaign can agree by chance depending on stack contents. The fixed reproducer
was repeatable on the recorded toolchain.
The row cleanup campaign can expose an abnormal exit in GCC's optimized
binary. The [minimal example](../tests/standalone_unwind.cpp) isolates the
same extra destructor calls with a simple counter.

## Related proofs and measurements

The [program logic tutorial](LogicTutorial.md) checks a C++ reference
function, frames caller resources and links a proof of main. See the
[verification guide](Logic.md) for Iris adequacy, the shared loop
and class clients, RAII and exceptions, the [independent applications](LogicTrial.md)
and the [audit](LogicAudit.md). Use `import Theseus.Logic` on the
proof side. The standalone interpreter imports `Theseus`.
See [source-directed proofs](Framework.md) for checked declaration selection,
step-by-step verification and the current support limits.

The [external project tutorial](Tutorial.md) starts in an empty
directory. Verify two callers, repair an incomplete loop invariant and
frame a custom ownership predicate with the public rules.

The [read-only array examples](../tests/framework/scalar/README.md) verify
`int lower_bound(const int* data, int size, int key)` and `count_equal`
with the same signature. Both return an integer directly and preserve the
input. A third example puts the pointer between scalar arguments.

Use the [capability index](Capabilities.md) to verify an external
application, extend a contract or trace a source feature through its
proof rules, linked callers and replay tests.

The [transfer trials](Capabilities.md#transfer-trials) track new
implementations and callers across three framework versions. Read the
[proof costs](FrameworkCosts.md) alongside the results. A checked
client can reuse an implementation that required manual proof.
The [clean reproduction guide](FrameworkAcceptance.md) covers source
generation, kernel replay, all three selections and the opt-in campaigns.

### Verify a library and its callers

The [library index](LibraryVerification.md) links the C++ inputs,
imported terms, public contracts, implementations, clients and tests.
Start with [one header and two callers](LogicTutorial.md). Larger
examples include a [move-only owner](UniqueSteps.md), [MiniVector
rollback](MiniVector.md), [generic algorithms](Generic.md)
and the unchanged [ring-span-lite header](Ring.md). The
[shared FIFO](ConcurrentFIFO.md) reuses the sequential queue
contracts in a two-worker model with scoped locking.
