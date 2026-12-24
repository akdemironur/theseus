# Differential properties

These tests use the [Ephyra generator and runner](https://github.com/datadog-labs/ephyra)
following its [startup guide](https://github.com/datadog-labs/ephyra/blob/main/STARTUP.md).
The C++20 rules determine the oracle. Clause references use [draft N4861](https://isocpp.org/files/papers/N4861.pdf). Each defined source goes to Theseus, GCC
and Clang. Both native compilers run at `-std=c++20 -O0` and `-std=c++20 -O2`.
The `floating_point` property also sets `-ffp-contract=off` at both levels.
The `publication` property adds `-pthread`. Module builds use the flags below.

The [concurrent FIFO campaign](Concurrent.md) has its own test target for
scheduled prefixes, exhaustive small histories and native observations.

- A literal returned from `main` must produce that value in all five executions
  ([basic.start.main]). Every compared result is in the range 0 through 255.
- A reference parameter aliases the caller's object. A value parameter gets a
  separate copy ([dcl.ref], [expr.call]).
- Unsigned arithmetic wraps, signed division truncates toward zero, and an
  unselected logical operand cannot mutate a variable or trigger UB
  ([basic.fundamental], [expr.mul], [expr.log.and], [expr.log.or]).
- Each permitted result of an indeterminately sequenced expression must be
  checked independently ([expr.call]). A compiler majority does not decide it.
- Undefined behavior checks use only the Theseus diagnostic ([expr.pre]).
  No native execution of those inputs is an oracle.

## Running the tests

Use Rust 1.88 or later, GNU `timeout`, GCC and Clang on x86-64 Linux. The
module, thread and library properties were tested with GCC 15.2, Clang 22.1
and the system C++ headers. From the repository root, run

```sh
lake build
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential generator
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential __ephyra_check -- --ignored --nocapture
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --test-threads=1 --nocapture
```

The first Rust command runs 53 tests covering 55 named generators. Each
generator gets 4,096 draws for `check_generator` and 4,096 for
`check_shrinker`. The second runs the 55 macro-generated tests used by
`ephyra check`, including shrink chains and mutations, with 10,000 draws each.
No CLI install is needed. The 256 distinct return values form the entire literal domain.
A low-diversity warning after all 256 have appeared is expected.

Set `CXX` to a GCC C++ driver, `CLANGXX` to a Clang C++ driver, and `THESEUS`
to an absolute CLI path to override discovery. Each program has a private
temporary directory. Native builds, binaries and the Lean CLI run with a
20-second timeout each. A normal exit of 124 is valid. Timeout diagnostics,
signals, compiler failures and unexpected output are errors.

When other tools may rebuild the CLI concurrently, pin a completed build for
the duration of the campaign. Lake can temporarily remove the target while linking.

```sh
bin=$(mktemp -d)
cp .lake/build/bin/theseus "$bin/theseus"
THESEUS="$bin/theseus" EPHYRA_TESTS=96 EPHYRA_SEED=8731209 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- scalars assignments objects pointers --test-threads=4 --nocapture
```

## Manual proof campaign

Run the [source replay property](SourceViews.md) separately to exercise
renaming, scope changes, overloaded functions and incorrect updates against
the same open proof. The property is opt-in.

The [framed client property](EffectClients.md) generates linked bodies and
independent callers with equal-valued locals in distinct storage. It also
measures a series of one to sixteen calls and replays an unmet precondition.

Run the separate [argument order property](argument_orders.py) to compare
the two allowed parameter initializations, the callee result and the final
local. Each case also checks an open callee proof, all caller outcomes,
two execution witnesses and rejection of a singleton postcondition.

```sh
lake build Theseus.Framework.Order
python3 fuzz/argument_orders.py --check
EPHYRA_SEED=427007 EPHYRA_TESTS=4 python3 fuzz/argument_orders.py --boundaries
EPHYRA_REPLAY=427007:1 EPHYRA_TESTS=0 python3 fuzz/argument_orders.py --shrink
```

On the recorded toolchain both campaigns above exit nonzero.
See [D1 and D2](../DISAGREEMENTS.md) for the minimized native comparisons,
the exact scope of `--report-d1` and fresh replays. The first run stopped
three cases before the proofs. The revised driver reports native failures
separately and completed 13/13 proofs on the three seeds including edges.
Eight cases matched on all four native runs. Five had two observations
outside the predicted and proved set. The strict result still fails.

The [one-off measurements](../docs/Ephyra.md) use a separate Ephyra
[example](examples/proofs.rs). Neither `scripts/check.sh` nor its
`--fuzz` option launches it. Use the same pinned dependencies and drivers
as above. Run from the repository root.

```sh
lake build Theseus.Library.Reverse.ClientGenerated Theseus.Library.Reverse.Body
lake build Theseus.Library.Queue.ClientStart Theseus.Library.Queue.Implementation
lake build Theseus.Library.Ring.History Theseus.Library.Ring.EndRule Theseus.Library.Ring.Recovery
lake build Theseus.Library.Concurrent.FifoExtract Theseus.Library.Concurrent.FifoCleanup Theseus.Library.Concurrent.FifoRun
export THESEUS_FIFO="$PWD/fuzz/fifo-runner"
lake build theseus Theseus
python3 fuzz/proof_campaign.py --check
EPHYRA_SEED=20261218 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py
EPHYRA_SEED=8731209 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py
EPHYRA_SEED=20261219 EPHYRA_TESTS=3 python3 fuzz/proof_campaign.py --boundaries
EPHYRA_REPLAY=8731209:5 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py reference
EPHYRA_SEED=386059 EPHYRA_TESTS=3 python3 fuzz/proof_campaign.py reverse --boundaries
EPHYRA_SEED=386167 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py queue --boundaries
EPHYRA_SEED=386179 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py dynamic --boundaries
EPHYRA_SEED=623135 EPHYRA_TESTS=1 python3 fuzz/proof_campaign.py unique --boundaries
EPHYRA_REPLAY=623134:0 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py unique
EPHYRA_SEED=623146 EPHYRA_TESTS=3 python3 fuzz/proof_campaign.py list --boundaries
EPHYRA_REPLAY=623146:1 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py list
EPHYRA_SEED=997497 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py search --boundaries
EPHYRA_REPLAY=997497:1 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py search
EPHYRA_SEED=20270120 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py ring --boundaries --jobs 2
EPHYRA_REPLAY=20270120:1 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py ring
EPHYRA_SEED=883235 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py refarray --jobs 2
EPHYRA_SEED=883236 EPHYRA_TESTS=2 EPHYRA_REPLAY=883235:1 python3 fuzz/proof_campaign.py refarray --boundaries --jobs 2
EPHYRA_SEED=883252 EPHYRA_TESTS=1 python3 fuzz/proof_campaign.py mini
EPHYRA_REPLAY=883252:0 EPHYRA_SEED=883253 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py mini --boundaries
EPHYRA_SEED=20270214 EPHYRA_TESTS=1 python3 fuzz/proof_campaign.py history
EPHYRA_REPLAY=20270214:0 EPHYRA_SEED=20270215 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py history --boundaries
EPHYRA_SEED=20270131 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py fifo
EPHYRA_REPLAY=20270131:1 EPHYRA_SEED=20270201 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py fifo --boundaries
```

Select `reference`, `branch`, `framed`, `loop`, `guard`, `reverse`, `queue`,
`dynamic`, `unique`, `list`, `search`, `ring`, `refarray`, `mini`, `history` or `fifo`, or omit the property to run all families.
Draw counts are per property. The first case of
each property gets its paired controls. `--check` runs generator and
shrinker checks plus source diversity, boundary, ID and replay checks.
`--boundaries` adds fixed cases. The default is serial. Each additional
worker with `--jobs` can use several GiB, especially on framed calls.
The driver runs `mini`, `history` and `fifo` cases one at a time with other workers idle
because the independent kernel witness has a large memory footprint.

The driver prints its private temporary directory first. It pins a copy
of the CLI and starts with empty regression storage. `inputs.json` records
the entire denominator before elaboration. Each subdirectory contains
`case.cpp`, `Program.lean`, the proof, audit, diagnostics and a manifest.
`results.json` records fixed and complete outcomes, the four native
samples in GCC O0/O2 then Clang O0/O2 order, controls and replay commands.
Check the exit status before reporting. The generated files and logs stay
outside the checkout. These runs can be repeated without saved Ephyra state.

Pass the directories printed by completed campaigns to
[`proof_report.py`](proof_report.py) to combine the counts. For example,
`python3 fuzz/proof_report.py "$first" "$second" "$edges" --baseline "$old1" "$old2"`
also matches earlier draws from the five original families. Omit
`--baseline` and its arguments when measuring just the current revision.
Use one toolchain and revision per group. The report checks the full input
lists, manifests, source digests and recorded axiom reports. Each earlier
point must have the same family, case, source, shape, specification,
fixed result, complete search and witness count. It checks native
membership separately in each run. Distinct shapes are counted within
each family. Reporting reads completed artifacts and does not rerun Lean.

The [concurrent FIFO family](proof_fifo.py) generates two scripts of one to
three operations each. A command pops into the worker's own output cell or
pushes 1, 2 or 3 into the shared queue. Capacity varies from one through
three. Each client uses the same queue header and scoped guards as
[parallel.cpp](../examples/library/parallel.cpp). The open proof matches
the imported worker calls, wrappers, guard, main and six external symbols.
It uses the public certified queue contract. A separate module links the
header implementation and derives prefix adequacy, race freedom,
linearizability and capacity bounds. It decodes both imported scripts
and accounts for every reply after join. It explains the final size with
tagged item conservation and proves cleanup in the last live state.

Python enumerates all serializations preserving each worker's order.
For every distinct predicted final size it overlaps the two initial
calls, selects a lock order and predicts each call, commit and reply.
A kernel-checked path from the freshly imported entry witnesses that
whole log and size. The same scripts and picks also run in the
[scheduler](Concurrent.md) using the hand client's queue methods.
The single-command pairs require an exact match of all visible histories.
Native checks link the same generated source with the reviewed
[runtime](../examples/library/parallel_runtime.cpp) and require membership
of each of four observed final sizes. They assume successful launches,
joins and lock operations. Paired controls reject aliased worker output
bindings and refute exclusion of a reached size. The histories and
schedules are bounded checks alongside the arbitrary-prefix proofs.

`--check` includes a synthetic reduction for the false claim that the
final size is deterministic. It starts with three pushes racing three
pops. Smaller proposals must retain the kinds of both overlapping initial
calls and at least two possible sizes. The minimum is a single push of
1 against a single pop at capacity one. Both the original and the minimum
run as imported proofs under `--boundaries`, with independent witnesses
for each possible size.

The [ring family](proof_ring.py) verifies linked clients of the pinned
ring-span-lite header. It fills one to four slots in increasing or decreasing
order, pushes one to four further values, then returns the oldest element.
Each Lean proof checks the sequence at every prefix against a Python list
oracle. The caller depends on the public operations and destructor. A separate
module links the selected implementation and derives the whole-program result.
The complete search uses `--coalesce` with 500,000 nodes and 5,000 steps per
path. As in other families a cutoff fails the check. Controls cover source,
declaration, header and selection freshness, an incorrect full-buffer rejection
policy and the stale pre-overwrite sequence. Five fixed cases include one-slot
replacement, wrapping an entire buffer and the largest generated client.

The [mini family](proof_mini.py) verifies callers of the same linked
MiniVector header as [vector.cpp](../examples/library/vector.cpp).
Each client catches copy error 72 and allocation error 71, checks the
destruction count and saved address, then grows from a borrowed element,
moves to fresh storage and makes zero through three redundant reserves.
The four fixed cases cover every pair of partial prefix lengths. Shrinking
reduces payloads while preserving both failure positions, the alias,
capacities and the redundant calls. The open Lean proof checks the exact
main shape, every handler branch, the final value and reclamation. A
separate kernel reduction witnesses the fixed result. The Python oracle
checks the CLI allocation trace by acquisition order, kind, extent,
release order and empty final boundary. Lean checks the same captured
trace against a pure schedule model. The connection from this particular
trace to the machine run is tested through the CLI. Complete search uses
`--coalesce`, 500,000 nodes and 10,000 steps per path. Controls alter the
source, declaration ID and header and reject an incorrect result, a
non-failing copy budget and reuse of a stale borrow after growth.

The [history family](proof_history.py) exercises the same header via
[arbitrary histories](../docs/MiniVector.md#arbitrary-histories-with-caught-failures).
It mixes size and capacity observations, clear, copy and move growth,
small reservations and an over-limit request, each with its own handler.
The two ordinary growth requests always exceed the current capacity.
An optional third request grows after either a clear or another reserve.
Shrinking preserves the method sequence and the rejection site.
The open proof checks every capacity prefix against a Python oracle,
then links the method contracts and proves the returned capacity.
The client reclaims both the local sources and the vector before its
final return. The trace check, witness and complete search use the
same limits and evidence as `mini`. In addition to freshness checks,
the controls reject a changed handler identity, zero as the final
capacity and the rejected length as a returned value.

The [refarray family](proof_refarray.py) verifies exchanges on two or
four references to integers or tracked objects. A draw fixes the type,
extent, interior aliases, zero through three exchanges, and a valid read
index. Shrinking keeps this structure while reducing the two payloads.
The model records object identity at each slot after every prefix,
including when distinct objects hold equal values. Lean checks the
entire prefix list, the private slot count, the open caller, both
specialization dictionaries and an independent witness. The five fixed
cases cover all four selections. The first case also checks edits to
the source, declaration ID, selection header and both nested headers,
a wrong result, an incompatible capacity and a foreign declaration
dictionary. Complete search uses `--coalesce`, 500,000 nodes and 2,000
steps per path.

The [search family](proof_search.py) selects signed or unsigned elements,
two or four cells and either a pointer or a class iterator. An Ephyra draw
supplies four two-bit values, endpoints and a key. Shrinking preserves the
selection and orders the endpoints within the chosen array. The generator
models operations from the first position through equality at the end or
a matching dereference. It checks the resulting index against a separate
first-match oracle and the retired-slot count against the Lean contract.
The open proof borrows just the interval and frames both sides. Eight
boundaries exercise the selection matrix, including an empty interval,
a repeated hit and a miss. In addition to source, declaration and header
freshness, controls cover a stale selection unit, a wrong capacity, an end
from a different array and a wrong result.

The [list family](proof_list.py) generates two independently owned
lists and a separate output. It checks an empty pop before insertion.
It optionally clears the first list twice and reuses it, then reverses
once or twice and returns the popped value early. The Python oracle
tracks node identities separately from payloads. Each checked execution
includes an exact allocation projection through destruction of both
lists. Controls refute a different result and an output alias. Shrinking
preserves both structural choices. Inputs range from 0 through 254.
The search budget is 100 million nodes, with completeness required even
for the two-reversal reuse case.

The [unique family](proof_unique.py) uses a fresh translation unit
including `examples/library/unique_int.hpp`. One shape moves a new integer
and checks the source zero to three times. A second assigns over a live
owner, self-moves, releases into a third owner, resets and catches the
value observed before unwinding. Payloads can coincide. The oracle
numbers allocations by acquisition order and compares the complete
release sequence and the empty boundary independently of the result.
The generated proof imports the open client before the implementation.
It supplies an unrestricted safety proof and an independent execution
with an exact allocation projection. Controls change the result and
the number of releases in addition to the three freshness checks.
Shrinking holds the control flow fixed. The generator limits payloads
to 0 through 254 for the native exit code.

The `reverse` family varies the active length from zero to four, the array
contents, optional prefix and suffix, one or two calls, and the index read
by the caller. It includes an empty range at one past the end. Each input
has a nonempty array and a readable return cell. The independent oracle
reverses a Python list slice at each call. Shrinking retains the layout,
number of calls and empty, singleton or multi-element class. These bounds
apply to test generation. The open caller theorem quantifies over arbitrary
prefixes, middles, suffixes and readable indices under the stated integer
and allocation bounds.

The driver keeps the function from `examples/library/reverse.cpp` unchanged.
It translates the generated file and checks the source positions and
syntax in Lean. `ReverseOpen.lean` establishes the caller from the public
contract before the link module imports the body proof. The dependency
audit requires the framed call, cleanup, open caller and real implementation.
The witness runs independently. Negative controls refute a changed result
and callee identity, then check stale source and edited import rejection.
The search budget for these cases is ten million nodes to cover two calls
of length four. Inconclusive search still fails the campaign.

The `queue` family builds an independent caller against an unchanged copy
of `examples/library/queue.hpp` in each private directory. It includes that
header by its relative path and passes the same path to `--link`. The
manifest captures the header digest as well as every expected push,
pop and output cell. A Python list supplies the oracle. The Ephyra tuple
chooses capacity one through three, declaration order, observer (size or
output), the push/pop pattern, initial value and a trace of one through
four operations. Shrinking keeps capacity, order, observer and pattern
bits while reducing the initial value or taking a shorter prefix. Fixed
cases include an empty pop, a rejected full push and capacity-one wrap.
Longer traces run separately in `queue_traces`.

The generated `QueueOpen.lean` uses only the program syntax and public
caller rules. The link module checks the imported header certificate and
applies the same implementation theorem to every client. The driver audits
these dependencies, prints the caller, implementation and closed proof
axioms, checks a separate witness, and requires complete search within ten
million nodes. Controls include a stale header as well as stale source,
an edited translation, a changed receiver and an incorrect postcondition.

The `dynamic` family links each new caller against the unchanged
`examples/library/reverse.hpp`. Each caller allocates a nonempty integer
array, reverses a subrange of length zero through five, saves one result
and deletes the array. The twelve layouts vary the offset, adjacent frames
and observed cell. They include a one-past empty range. Shrinking preserves
the layout and distinguishes empty, singleton and longer ranges.

`DynamicOpen.lean` uses the public reverse contract. Its dependency audit
requires array allocation, ownership transfer, the borrowed call, release
and local cleanup. The implementation and caller meet at a checked header
link. The driver compares fixed and complete results with the list oracle
and all four native runs, and separately checks the CLI storage history.
An independent Lean witness shows that one execution acquires and releases
the same array of the predicted extent with an empty final live inventory.
Controls reject a wrong result, a different extent for the fixed history,
stale source or header and an edited translation.

The historical `--before` comparison covers the original five families,
since that checkout predates the library rules.
To compare the pre-repair interface with the current version, build a
separate baseline from the identified revision. The following reuses
the pinned Lake package checkouts.

```sh
old=$(mktemp -d)
git archive 47957c6 | tar -x -C "$old"
mkdir -p "$old/.lake"
cp -a .lake/packages "$old/.lake/"
(cd "$old" && lake build)
for seed in 20261218 8731209; do
  EPHYRA_SEED=$seed EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py --before "$old"
done
for family in reference framed; do
  EPHYRA_TESTS=0 EPHYRA_REPLAY=8731209:5 python3 fuzz/proof_campaign.py "$family" --before "$old" --shrink
done
EPHYRA_TESTS=0 EPHYRA_REPLAY=20261218:0 python3 fuzz/proof_campaign.py loop --before "$old" --shrink
```

`--before` applies the old public rules to exactly the same imported
program. Both sides use the same independent prediction. Only the two
documented proof diagnostics qualify for `--shrink`. Each Ephyra candidate
retains the statement form, threshold position and iteration class as
applicable. The driver regenerates and checks the full case including the
repaired partner. A different diagnostic, missing tool, cutoff or failing
partner stops the reduction. Inspect `minimum.json` and the linked case
directories for the original and reduced clients.

## Interpreting a mismatch

The harness checks independently calculated expectations for defined
programs. If a native sample fails that comparison, the shared runner
also queries Lean on the same input paths, including any module interface,
with 500,000 nodes and fuel 2,000. It prints [diagnostic evidence](tests/differential/comparison.rs)
for each successfully observed byte and compares the complete model set
with the independent answers separately. A missing sample, incomplete or
malformed report, non-byte value, inconsistent fixed run, UB, unsupported
execution or termination prevents a negative compiler comparison.
A valid incomplete report preserves its model witnesses. When only
the separate fixed execution reached a byte, the diagnostic says so
explicitly. It never inserts that byte into the exploration report.
A timeout or compilation failure supplies no native exit.

The runner does not certify C++ coverage. Review the source and its
callees, translation, target, flags, standard interpretation and
definedness before treating a mismatch as a potential conformance issue.
The [Lean gate](../Theseus/Comparison.lean) specifies that distinction.
The Rust parser and native execution remain outside its proof. Never
use the absence of modeled UB as permission to run an unreviewed source.

## Properties and limits

A clean [serial differential run](../COVERAGE.md#current-measurements)
checks 2,916 generated draws and 177 fixed cases, for 3,093 defined cases
and 12,372 native executions. It also checks 204 separate
undefined-behavior diagnostics, thirteen termination outcomes, 14 translation errors,
and Lean-only sets for 36 prvalue, 12 bound, 28 rollback and ten evaluation-order cases. These totals exclude generator self-checks, remembered regressions
and the explicitly invoked compiler reproductions. The differential target
has 168 ordinary Rust tests and 90 ignored tests, including the 55 macro checks
above. The separate concurrent target has five ordinary tests and one
ignored generator check.

| Test | Default draws | Scope |
| --- | ---: | --- |
| `returns` | 16 | Literal returns from 0 through 255 |
| `fallthrough` | 8 | Normal scope exits and implicit zero return |
| `scalars` | 64 | Value/reference parameters, shadowing, recursion, loops, comparisons, assignments, integer operations, conversions and short circuits |
| `scalar_sweep` | 19 fixed | One case per scalar template, including the while loop missed by the first 64 random draws |
| `assignments` | 16 | Up to ten independently chosen integer operations on a 32-bit unsigned variable |
| `class_argument_orders` | 32 + 9 fixed | Independent placements, cross-reads, braced sequencing and two possible constructor orders |
| `argument_order` | 8 | Both legal outcomes for postfix-increment arguments |
| `evaluation_orders` | 64 + 2 fixed | Delayed reference loads, two writes, argument grouping, comma, shifts and logical gates |
| `evaluation_order_faults` | 10 fixed, Lean only | A throw competing with division, remainder or overflow, plus sequenced controls |
| `call_schedules` | 8 + 1 fixed | Four calls across two addition subexpressions, checked against all 24 permutations |
| `paren_lifetimes` | 64 + 6 fixed | Ordered aggregate and array initialization, defaults, narrowing, constructor choice, temporary lifetimes and rollback |
| `paren_diagnostics` | 2 fixed | Lean-only reads of expired direct reference elements |
| `rejected_aggregate_forms` | 8 fixed | Syntax-only checks for excess clauses, brace elision, narrowing, a missing reference initializer and a deleted default constructor |
| `array_rollback_controls` | 3 fixed | Ordinary call argument, throwing first initializer and an existing referent |
| `array_rollback_lean_only` | 28 fixed | Completed prefixes, pending bindings, structural rows and normal destruction in both modes |
| `dynamic_arrays` | 64 + 2 fixed | Bounds, ordered scalar and class prefixes, zero-filled suffixes, multidimensional rows, rollback and deletion |
| `array_bound_lean_only` | 12 fixed | Negative, short and exact-fit bounds in both Lean modes |
| `glvalue_lifetimes` | 64 + 4 fixed | Conditional, comma, array and base reference paths, existing objects and call results |
| `glvalue_diagnostics` | 4 fixed | Lean-only reads of expired conditional, indirect and comma results or an escaped temporary |
| `prvalue_lifetimes` | 64 + 1 fixed | Aggregate results, reference members, calls, discarded objects and new-initializers |
| `prvalue_results_lean_only` | 36 fixed | Lean-only disputed aggregate result forms, checked in fixed mode and complete search |
| `extended_lifetimes` | 64 + 3 fixed | Recursive binding, separate argument cleanup, array referents and exceptions |
| `extended_diagnostics` | 3 fixed | Lean-only uses of expired references and an escaped referent address |
| `converted_call_orders` | 64 + 3 fixed | Argument loads, reference binding, signed-to-unsigned conversions and throwing parents |
| `nested_call_orders` | 64 + 1 fixed | Unary chains under addition and subtraction, returned references and pointers, independent exact sets |
| `exit_cleanup` | 8 | A loop exits via `break` after initializing a local from a same-type prvalue |
| `pointers` | 24 | Arrays, identity, mutation, dynamic storage, pointer to unsigned long and back |
| `reverse_slices` | 32 + 10 fixed | Reversal of initialized subranges on automatic and dynamic storage, disjoint frames, a second reversal, identity controls |
| `tracked_moves` | 16 + 4 fixed | Rvalue construction, assignment identity, moved-from reuse, plan identity and saturated counts |
| `mini_growth` | 24 + 23 fixed | Live prefixes, copy and allocation rollback, self-aliasing append, move growth and retry |
| `list_traces` | 24 + 10 fixed | Interleaved list operations, ordered prefix drains and early return with live nodes |
| `unique_transfers` | 24 + 4 fixed | Two owners, release and adoption, move construction and assignment, reset, self-move and caught exceptions |
| `dynamic_inventory` | 24 + 3 fixed | Borrowed dynamic reverse, scalar and zero-length companion allocations, disposal order and live-state boundary |
| `queue_traces` | 24 + 6 fixed | Interleaved calls to two queues borrowing disjoint slices, prefix drains, sentinels, retries on full and empty, wraparound |
| `ring_traces` | 8 + 5 fixed | Positive-capacity upstream rings, both push overloads, overwrite, draining, reuse, all observations and iteration at every prefix |
| `ref_array_exchange` | 12 + 4 fixed | Borrowed arrays of int and Tracked, repeated references, endpoint exchanges, saved references and stable payloads |
| `cursor_trace` | 24 + 5 fixed | Ordered dereferences and increments strictly before a const end, then equality or inequality and a position check |
| `cursor_search`, `pointer_search` | 24 + 5 fixed each | First matching position or end in a valid subrange using a class iterator or raw pointer, with one unchanged cell checked per call |
| `objects` | 24 | Constructors, member access, copy, move, destructor order and temporary cleanup |
| `combinations` | 24 | Aliasing across scopes, method calls from recursive functions, dynamic arrays, pointer casts in functions and unspecified pointer equality |
| `heap_cleanup` | 8 | One dynamically allocated record and cleanup at delete |
| `indirect_reference` | 8 | Bind a returned reference before destroying its argument temporary, with no later access |
| `member_initializers` | 8 | A default member initializer reads an earlier member |
| `aggregate_initialization` | 8 | Aggregate containing a nontrivial member and a dependent default member initializer |
| `member_layout` | 8 | Equality at adjacent and separated scalar members, ordering within one record |
| `nested_members` | 64 | Member initialization, identity, implicit copy and move, cleanup after return, loop exits, temporaries and delete |
| `expired_members` | 3 fixed | Lean-only reads of a member or its scalar after owner cleanup |
| `record_arrays` | 64 | Automatic and heap arrays, array decay and pointer identity, default and partial lists, construction and destruction order |
| `array_diagnostics` | 5 fixed | Lean-only checks for expired elements, bounds violations and incorrect delete |
| `member_array_lifetimes` | 64 | Scalar and class array fields, dependent initializers, copy, move, lifetime and throwing construction |
| `standalone_arrays` | 64 | Automatic arrays, temporary references, variable and zero first bounds, default initialization and cleanup after exceptions |
| `exact_lifetime_histories` | 22 fixed | Thirteen word controls and mutations, six row cases, lifetime repair, a trace example and a runtime-bound control |
| `exact_local_rollback_model` | 2 fixed, Lean only | Cross-row failure in an explicit or omitted initializer, also checked in strict D21 tests |
| `standalone_array_diagnostics` | 7 fixed | Lean-only checks for indeterminate cells, bounds, expired rows and invalid deletion |
| `local_initialization` | 64 | First writes, scalar and pointer aliases, earlier-element reads, inferred bounds, class construction and cleanup |
| `first_writes` | 64 | First writes and untouched neighbors in scalar and array declarations, empty lists, aliases and shadowing during unwinding |
| `local_init_diagnostics` | 18 fixed | Lean-only indeterminate reads and access before a scalar or class element's lifetime begins |
| `inplace_initialization` | 64 | A local's address in its initializer, alias retention across calls, recursive declarations, aggregate and constructor destinations, temporary cleanup |
| `inplace_diagnostics` | 8 fixed | Lean-only premature scalar reads and writes, early member access and calls, and an expired alias |
| `member_initialization_phases` | 64 | Calls after base initialization, first writes to omitted members, earlier fields in nested aggregates and arrays, saved addresses and partial cleanup |
| `member_phase_diagnostics` | 10 fixed | Lean-only calls before base initialization, premature writes, indeterminate reads and access to unconstructed members |
| `multidimensional_members` | 64 | Row identities, references, nested fillers, copy and move, construction order and failed cleanup across row boundaries |
| `matrix_diagnostics` | 7 fixed | Lean-only row bounds, one-past subtraction, stale rows and indeterminate reads |
| `default_member_initializers` | 64 | Earlier subobjects, inherited storage, references, suppressed side effects, array copies and failed initialization |
| `recursive_zero_initialization` | 64 | Typed zeros, implicit and defaulted constructors, arrays, virtual bases, references, prvalue wrappers and overrides |
| `aggregate_result_object` | 1 fixed | Single same-type aggregate prvalue initializes the destination directly |
| `default_init_diagnostics` | 6 fixed | Lean-only indeterminate reads without preliminary zeroing |
| `large_array_copies` | 64 | Copy and move 33–41 elements, test source mutation, pointer fields and cleanup of a failed copy |
| `member_array_diagnostics` | 4 fixed | Lean-only bounds, expired scalar and class elements, and an escaped pointer into an unwound prefix |
| `partial_construction` | 64 | Unwinding partially built members and arrays, handler selection, nested catches, exception identity and rethrow |
| `nested_rollback_orders` | 24 + 3 fixed | Shared writes in two member destructors, declaration order, failure after zero, one or two adoptions |
| `throwing_destructors` | 8 | A destructor throws during a return or break, reaching the handler around that jump |
| `exception_diagnostics` | 3 fixed | Lean-only reads through pointers to an unwound local, an expired exception object and a destroyed member |
| `class_exception_lifetimes` | 64 + 6 fixed | Exact outcomes of direct throws, constructor failure, reference catches, rethrows, handler jumps and exception destructors |
| `class_exception_diagnostics` | 4 fixed | Lean-only expired exception and field aliases, including rethrow, and invalid deletion |
| `termination` | 13 fixed | Lean-only checks for uncaught throw, invalid rethrow, non-throwing function and destructor, and a second throw during cleanup |
| `base_conversions` | 64 | Pointer and reference conversions, repeated and shared bases, initializer order, unwinding, copying and moving |
| `base_diagnostics` | 3 fixed | Lean-only checks for expired base objects and deletion through a nonvirtual base |
| `scalar_replacement` | 64 + 1 fixed | Repeated placement, pseudo-destruction, aliases, shadowing, evaluated initializers, failure and retry |
| `union_lifetimes` | 64 + 3 fixed | Default, empty, positional and designated lists, same and different active members, exceptions before and after assignment |
| `union_diagnostics` | 10 fixed | Lean-only premature and inactive reads, including a failed switch |
| `reference_placement` | 64 | Named reference targets, conditional lvalues, shadowing, scope exit and retry |
| `class_replacement` | 64 + 2 fixed | Transparent aliases, explicit destruction, preserved exit order, failure, retry, and braced constructor sequencing |
| `class_reference_placement` | 64 | Class references bound to either complete owner, inner scopes, mixed-name retries and disjoint nested replacements |
| `class_member_replacement` | 64 + 1 fixed | Nested aliases, implicit destructors, failed argument or member, rollback and retry, unused deleted default constructor |
| `class_member_diagnostics` | 12 fixed | Lean-only gaps, repeated destruction and missing replacements in nested records |
| `class_reference_diagnostics` | 10 fixed | Lean-only alias access during lifetime gaps, repeated calls and missed replacements |
| `class_placement_diagnostics` | 12 fixed | Lean-only lifetime access, repeated destruction and missing implicit destructor targets |
| `reference_placement_diagnostics` | 9 fixed | Lean-only alias access after lifetime end, during reuse and before a first write |
| `placement_diagnostics` | 20 fixed | Lean-only access during placement, after failure or lifetime end, and reads before a first write |
| `whole_array_comparisons` | 64 | Exact outcome sets for whole-array addresses, ordinary and heap rows, references and member layout |
| `retained_subobject_storage` | 64 | Addresses of destroyed members, bases, elements and failed destinations during sibling rollback or normal teardown |
| `retained_diagnostics` | 9 fixed | Lean-only value access, calls, nested member selection, conversions via ended bases and use after storage release |
| `base_initialization_phases` | 64 | Pointer and reference conversions to direct, indirect and shared bases during construction, unwinding and destruction |
| `base_phase_diagnostics` | 8 fixed | Lean-only conversions before the owner or a required base starts construction, or after a sibling finishes destruction |
| `virtual_dispatch` | 64 | Final overriders, hidden and qualified calls, construction and destruction phases, virtual deletion |
| `dispatch_diagnostics` | 2 fixed | Lean-only calls through expired base pointers and references |
| `floating_point` | 64 | Binary32 and binary64 arithmetic, exact representations, conversions, signed zero and quiet NaN comparisons |
| `floating_diagnostics` | 4 fixed | Lean-only out-of-range conversions and division by positive or negative zero |
| `function_templates` | 64 | Value and reference parameters, explicit and implicit specialization, overloading, nesting and recursion |
| `template_diagnostics` | 2 fixed | Lean-only invalid dereferences in or after instantiated functions |
| `constant_evaluation` | 64 | Constant and runtime uses of the same functions, local mutation, recursion, conditional throw and template calls |
| `rejected_constants` | 4 fixed | Syntax-only rejection by both native compilers and Theseus before executing Lean rules |
| `module_imports` | 16 | Exported aggregate, mutation via a reference, ordered module and importer initialization |
| `module_internal_linkage` | 8 | Same-named private functions in two units and an imported integer in a partially initialized array |
| `hidden_module_names` | 2 fixed | Rejection of imports using a non-exported function or type |
| `standard_arrays` | 16 | `std::array<int,N>` indexing, element aliases, range-for by value or reference, continue and break |
| `standard_bounds` | 2 fixed | Lean-only access past the last element or with a negative index |
| `publication` | 8 | Two joined threads with release store and acquire load, allowing both zero and the published payload |
| `publication_diagnostics` | 3 fixed | Lean-only checks with the store, load or both relaxed |
| `diagnostics`, `memory_diagnostics` | 7 each | Lean-only UB examples, never compiled to native binaries |

The templates in [programs.rs](tests/differential/programs.rs) also compute the
expected result in Rust. The scalar, pointer and object parameters range
from 0 through 63 and 0 through 8. Loop counts and recursive descents are bounded by eight,
each evaluated divisor is positive, and all shift counts are below 32.
The assignment generator starts anywhere in the entire 32-bit domain. It can
shrink by deleting subsequences or reducing individual operands. It folds all
four result bytes into the exit code with XOR. The array index is reduced
modulo three. Allocation is assumed to succeed.

The pointer round trip compares only the recovered pointer and pointee
[expr.reinterpret.cast]. Comparing a pointer one past one complete object with
the beginning of another allows either Boolean result [expr.eq]. For the plain
structs here the chosen x86-64 ABI fixes the relative offsets of scalar members. The `member_layout` property checks one-past equality at adjacent and
separated fields and declaration order between actual member pointers
[expr.eq], [expr.rel]. It returns only a check number or zero.
The object examples use explicit special
members and observable destruction on block exit or at the end of a full
expression [class.copy.ctor], [class.dtor], [class.temporary].

### Reversing borrowed slices

The [generator](tests/differential/reverse.rs) specializes the caller of
[reverse.cpp](../examples/library/reverse.cpp), retaining its definition.
Draw a prefix and suffix of zero to two sentinels each and zero to seven
signed 32-bit values. Choose automatic or dynamic storage and one or two
calls. A completely empty automatic input gets a spare suffix cell.
The dynamic case assumes successful allocation and always deletes the
original pointer, including for a zero-length allocation. This measures
access to the live array. The observed integer cannot certify reclamation.

All cells are initialized before either call. For a slice of length
`n`, the initial pointer offset plus `n` is at most the extent.
An empty slice can start one past the end. The condition `i < n - 1`
admits a swap only when both indices are in bounds and distinct after
decrementing `n`. All index arithmetic stays between −1 and 11.
Pointer addition stays within the same array
([expr.add/4](https://timsong-cpp.github.io/cppwp/n4861/expr.add#4)).
The argument expressions read no mutable shared state. The swaps copy
values without doing arithmetic on them.

Rust reverses only the active sublist. The generated caller compares
every cell and a separate automatic object after each call. The second
comparison uses the original contents. Success returns zero. The first
mismatch returns its check number, at most 24. A synthetic control
predicts that the first reversal was the identity. The Ephyra shrinker
retains distinct endpoints and reduces the five-element slice to
`[0, -1]`. The correct observers return zero on both inputs. The wrong
observers must return 3 and 1 respectively. The minimum and four small
companions require complete search. Other cases require either a complete
singleton set or an explicitly counted node cutoff with that sole witness.

```sh
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential reverse_generator -- --exact
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential reverse_slices -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential reverse_slices -- --exact --nocapture
EPHYRA_SEED=986501 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential reverse_slices -- --exact --nocapture
```

### Dynamic storage and temporary borrows

The [allocation generator](tests/differential/allocation.rs) tracks three
concurrent allocations. It lends a valid subrange of the first array to
one or two reverse calls, preserves a separate integer and a spare empty
array, then restores the borrow and releases all three in one of six
orders. It also checks that deleting typed null pointers has no storage
effect. Each caller checks every cell after each call. Shrinking changes
array contents, extent, subrange, order or number of calls, rebuilding
all ownership and cleanup obligations from the smaller input.

The model's `--allocations` projection runs separately from the counted
rule trace. The oracle numbers blocks by first acquisition, compares
every kind, extent and disposal, and requires zero dynamic blocks at the
last live state. Parser controls reject missing boundaries, malformed
release histories and duplicate identities using synthetic events only.
Three small programs require complete search. Larger draws separately
report incomplete node searches. These programs assume successful
allocation and do not treat cutoffs as exceptions.

```sh
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact dynamic_generator allocation_projection_controls
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential dynamic_inventory -- --exact --nocapture
EPHYRA_REPLAY=20261218:13 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential dynamic_inventory -- --exact --nocapture
EPHYRA_SEED=986519 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential dynamic_inventory -- --exact --nocapture
```

### Unique ownership

The [transfer generator](tests/differential/unique.rs) links each new
client to [UniqueInt](../examples/library/unique_int.hpp). Each of the
two slots is empty or owns one distinct allocation. A caller can reset
to null or to a fresh object, move directly or through a move constructor,
adopt a released pointer or discharge it with scalar delete. Self-move
preserves the current object. Each observation borrows a pointer within
one block and checks the expected nullness and stored value. Distinct
values identify allocations even when both slots are full.

The oracle records acquisitions and disposals, leaving the inventory
unchanged when ownership moves. It checks reverse-order cleanup on return
and on a caught integer exception. A transfer and any adoption or disposal
of the raw pointer are one shrinkable action. Every reduced sequence ends
with the same cleanup obligation. Four fixed programs require complete
search with an eight-million-node budget. Generated draws keep the usual
500,000 nodes and report incomplete searches separately.

```sh
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential unique_generator -- --exact
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential unique_transfers -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential unique_transfers -- --exact --nocapture
EPHYRA_SEED=986529 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential unique_transfers -- --exact --nocapture
```

### List traces

The [list generator](tests/differential/list.rs) links a fresh client
to [IntList](../examples/library/int_list.hpp). Each trace interleaves one
through six pushes, pops, reversals and clears across two independent
lists. The oracle stores each node identity alongside its payload. Equal
payloads can therefore reveal distinct disposal orders. The observation
after every prefix checks both empty flags, each pop status and output,
the remaining contents in order and an empty retry with unchanged output.
A fresh final run leaves the two lists to their destructors on early return.

The allocation projection compares every acquisition and release by
identity, including those during cleanup. The oracle expects no storage
events during reversal. All actions admit empty lists, so shrinking a
trace or switching sides leaves the remaining actions valid. Four short
prefix companions require complete search. Longer histories use 50,000
steps and 500,000 nodes, and record incomplete node searches separately.

```sh
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential list_generator -- --exact
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential list_traces -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential list_traces -- --exact --nocapture
EPHYRA_SEED=986533 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential list_traces -- --exact --nocapture
```

### MiniVector growth and rollback

The [MiniVector generator](tests/differential/mini.rs) starts with zero
to three elements and executes one to five operations against the
[linked header](../examples/library/mini_vector.hpp). The oracle assigns
identities to the table and each live element. It checks the contents,
capacity, destruction count and exact release order, including temporary
allocations during a failed transfer. A nonempty vector keeps the same
first element address across failed growth and operations without growth.

The guard cases keep an existing borrow and arm both counters before
trying a negative or excessive request or a push from another plan.
The checks cover both reserve methods, including requests at the largest
signed 32-bit value. Every guard preserves the credits and the previous
element identities.

For insertions and growth, the generated fault selector chooses the
first, middle or final allocation
or copy in the next operation. Shrinking recomputes the selected position.
After a failed attempt the client inspects the surviving object, disables
the failure and retries. Move growth has no copy step, so an armed copy
counter must be unchanged. Allocation failure is an explicit throw before
acquisition. Native runs never rely on exhausting the host allocator.

Six short cases require complete search. Seventeen fixed longer traces and
generated histories use 100,000 steps and 500,000 nodes. A node cutoff
with the expected witness is counted separately from complete results.

```sh
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential mini_generator -- --exact
EPHYRA_SEED=20270116 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential mini_growth -- --exact --nocapture
EPHYRA_REPLAY=20270116:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential mini_growth -- --exact --nocapture
EPHYRA_SEED=20270117 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential mini_growth -- --exact --nocapture
```

### Moving tracked elements

The [generator](tests/differential/tracked.rs) maintains three addresses
under two longer-lived plans. The second object takes the first payload
by move construction. Each assignment either preserves one object or
transfers a value and zeroes its source. Check all payloads, plan
associations and the returned reference after each operation. Copy
budgets of zero distinguish accidental copies. The final reverse deletion
checks each counter, including saturation, and the allocation trace.
All signed inputs lie between −128 and 127. No arithmetic on a payload can
overflow. Shortening a trace or reducing indices preserves every lifetime.
Use the [D71 replay](../DISAGREEMENTS.md#d71--assigning-through-named-object-pointers)
for the original frontend case.

```sh
EPHYRA_SEED=623232 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential tracked_generator -- --exact --nocapture
EPHYRA_SEED=623231 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential tracked_moves -- --exact --nocapture
EPHYRA_REPLAY=623231:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential tracked_moves -- --exact --nocapture
EPHYRA_SEED=623233 EPHYRA_TESTS=22 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential tracked_moves -- --exact --nocapture
```

### Exchanging references in a fixed-length array

The [reference generator](tests/differential/ref_array.rs) chooses two
live objects, a bit per slot designating one of them, and zero through
three exchanges. The [selected operations](../examples/library/ref_array_instances.hpp)
use two and four slots of `int` or `Tracked` from the MiniVector header.
The selector is included in each translation unit. The linked API under
test is `borrowed::RefArray` and `borrowed::exchange_ends`. Clients
never call the function that forces instantiation.

The Rust model swaps identities and tracks payloads independently.
Every client checks the size, all resulting addresses, the value of
an earlier reference and an indexed result. For tracked objects it also
checks that exchanging references caused no destruction. The fixed cases
include repeated identities, equal values in distinct objects, a no-op
history and repeated exchanges. Each complete comparison uses
`--all --coalesce`, 500,000 nodes and fuel 100,000.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential ref_array_generator -- --exact
EPHYRA_SEED=883211 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential ref_array_exchange -- --exact --nocapture
EPHYRA_REPLAY=883210:2 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential ref_array_exchange -- --exact --nocapture
```

### First match in a subrange

The [search generator](tests/differential/search.rs) emits clients
of [two function templates](../examples/library/search.hpp) using a
[common selection](../examples/library/search_selection.cpp). Both
families use the same generator and Rust slice oracle. Use the same
seed for paired inputs. Each client makes one call and compares one
selected cell with its original value, returning 99 on a mutation.
The model must report the complete singleton set containing the
absolute index of the first match or the subrange's upper endpoint.
Each native compiler run must return the same value.

Each array has two or four initialized elements of type `int` or
`unsigned`. The signed mapping shifts values down by two. Sort the
two endpoints after reduction modulo the capacity plus one. Empty
ranges and one-past endpoints are valid. Only increments and reads
strictly before the endpoint are permitted. Each family includes
five fixed inputs for empty ranges, duplicates, a proper subrange,
a match at the last element and a miss. A third family, `cursor_trace`,
emits a direct walk of zero through four increments, checks each
dereferenced value and compares against a const end. It may stop early.
These three tests use four million nodes and fuel 2,000. A cutoff fails
the test. The search family in the generated proof campaign separately
checks the shared Lean theorem for both scalar types.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential search_generator -- --exact
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact cursor_search pointer_search cursor_trace --test-threads=1 --nocapture
```

### Overwriting ring clients

The [ring generator](tests/differential/ring.rs) emits C++20 clients of
the pinned upstream header against the [shared selector](../examples/library/ring_selection.cpp).
Choose an initialized array of one to four `int` cells and one to six
operations. A push takes a signed sixteen-bit literal or a disjoint
local lvalue. An attempted pop on an empty model becomes just an
observation. The client never calls an operation requiring a nonempty
ring until checking that precondition. Each iterator expires before
the next mutation.

Keep the last capacity-many values of an independent Rust deque
after each insertion. Check every prefix, including the empty one,
for its size, capacity, emptiness, fullness, first and last elements
when present, exact iteration order and a weighted sum. The largest
possible magnitude of that sum is `(1+2+3+4)*32768`. All successful
comparisons return zero. A capacity-one negative control expecting
the full push to leave 11 in place returns one after inserting 22.
Two fixed traces exercise repeated overwrite, non-power-of-two wrap,
draining and reuse. The empty-construction companion requires a
complete outcome set. Both longer fixed traces count node cutoffs
separately. All fixed and generated inputs check the fixed policy,
four native runs and a complete coalesced search with 100,000 fuel
and 500,000 nodes. Each coalesced run must contain just the expected
outcome. The coverage log reports those exact sets in a separate
counter from the depth-first controls.

```sh
(cd third_party/ring-span-lite && sha256sum -c SHA256SUMS)
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential ring_generator -- --exact
EPHYRA_SEED=20270104 EPHYRA_TESTS=4 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential ring_traces -- --exact --nocapture
EPHYRA_REPLAY=20270104:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential ring_traces -- --exact --nocapture
```

### Borrowed FIFO clients

The [queue generator](tests/differential/queue.rs) emits separate
translation units with a real `#include "queue.hpp"`. Both Theseus
execution modes use `--include` and `--link` with the
[library header](../examples/library/queue.hpp). Native compilations
use the same include directory with `-I`.

Choose two capacities from 1 to 4, an initial offset and a gap from
0 to 2 each, and keep one trailing sentinel. Both queues borrow
disjoint ranges of one initialized array. Each has a distinct output
cell. Generate 1 to 12 interleaved pushes and pops with signed 16-bit
payloads promoted to `int`. The largest index sum is 6 and both divisors
are positive. Each call is sequenced before observations of its effects.
Shrinking a capacity or removing an operation regenerates every
dependent expectation. Both full and empty attempts are legal.

Each fresh prefix compares every Boolean, both output cells and both
sizes with two independent Rust sequences. The caller drains both
queues in FIFO order and retries an empty pop on each. Once both
borrows end, it compares every storage slot and sentinel. A separate
cursor advances only on accepted pushes and predicts those physical
writes. The expected pop values come entirely from the sequences.
The first failing prefix gives the exit code. All prefixes passing
gives zero. Fixed traces exercise retries and repeated wraps.

Four small comparisons require complete exploration, including
adjacent slices and a false prediction that a full push succeeds.
Its positive partner checks rejection and pops the original element.
The wrong observer must return 2. Longer traces use 100,000 fuel and
500,000 nodes, requiring a complete singleton or an explicitly counted
node cutoff with the same sole witness. These executions complement
the [sequence and arithmetic proofs](../docs/Circular.md).

```sh
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential queue_generator -- --exact
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential queue_traces -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential queue_traces -- --exact --nocapture
EPHYRA_SEED=986509 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential queue_traces -- --exact --nocapture
```

### Lifetime observations

The [bounded checker](tests/differential/trace_check.rs) compares every
recorded event with an expected kind, slot and generation. Fixtures give
the expected words or construct them from their own declared completion
prefixes, independently of Lean and compiler output. Entry, completion,
failure and destruction use codes 0 to 3. A slot is a test label, distinct
from the generation of a particular attempt. A mismatch is sticky. Extra
events set overflow without touching the table and a short history fails
the final length check. See the [acceptance proof](../Theseus/TraceCheck.lean)
and [instrumentation assumptions](../DESIGN.md#how-can-a-bounded-result-certify-a-lifetime-history).

The [lifetime cases](tests/differential/lifetimes.rs) apply this check
to ordered arrays (0–2) and failed construction (0–4). Each also checks
the full arithmetic payload, with no final modulus. In a successful
two-by-two standalone array, the completion order is 1, 2, 3, 4 and
the destructor order is 4, 3, 2, 1. When slot four throws, the failed
attempt follows three completions. Cleanup then visits 3, 2, 1.
The four-element local initialization case and ordered and failing
matrix cases use the same checker. A failed matrix copy has distinct
source and destination slots. The source survives the handler.

The [member-array cases](tests/differential/member_arrays.rs) include
a later initializer reading an earlier array slot, copies with separate
storage and selected element copy and move constructors. Shapes 4–11
observe owner, sibling and nested lifetimes where instrumented. In
shape 6, default elements have no log argument. The owner checks both
initialized states and assigns labels, so only destruction order is
recorded. In 7 and 8, a distinct exception code checks default failure
separately. The word covers the other elements and their rollback.
It cannot identify the throwing default element or its entry order.
A failure inside a nested item instead records the failure directly
and requires destruction of its completed child before earlier items.

The repair test reuses one slot. Generation one is explicitly destroyed,
generation two fails, and automatic cleanup sees generation three.
This records which object the destructor observes. It cannot distinguish
a stale obligation routed to the new object from legitimate transparent
replacement if both produce the same events. The obsolete-generation
mutation checks the recorded tag. Mutations inject event data only.
No test deliberately calls a destructor on a failed or dead object.

Separate member, base, exception, large-copy and other arithmetic tests
still check bounded scalar results. An agreement on a scalar alone makes
no claim of exact history equality. At seed 20261218 the 64-draw member,
record array and member-array properties reach all twelve shapes each.

The six larger copy shapes include pointer aliases, user-provided copy
and move constructors, and xvalues that select a const copy. A constructor
can change an element the copy loop has yet to read. In the throwing cases
the test counts completed elements and checks their reverse order. The
source and all stored pointers remain live through each observation.

When construction throws, only completed subobjects are destroyed, in reverse
order [except.ctor]. The partial-construction trace records entry to the
failing constructor and the destruction of each completed sibling. The same rule applies to local
objects and dynamic allocations. Rethrowing preserves the exception object
[expr.throw]. A handler taking `int&` can modify it, while changes to a by-value
copy leave the original unchanged [except.handle]. The tests also cover a
rethrow from a called function and restoration of the active exception after
a nested handler returns. A destructor declared `noexcept(false)` can throw
while leaving a protected block normally. The handler still applies while
destroying the block's objects [stmt.jump], [except.handle]. The thirteen
`termination` cases check exit status 5 and
the CLI's reason for calling `std::terminate` [except.terminate]. They never
run a native executable.

The [nested rollback generator](tests/differential/nested_rollback.rs)
varies field order independently of written initializer order. The two
bodies add a positive delta and assign twice the old value plus a bias.
Composing the operations in the other order changes the answer by the
delta. A wrong catch payload, fallthrough and the failed owner's destructor
have separate sentinel results. The three fixed controls fail before
First, before Last and after both members. The terminating variant runs
only in Lean. Native results check the final integer. The [machine
proofs](../docs/Rollback.md) separately check adoption and entry sequences.

The [standalone array generator](tests/differential/local_arrays.rs)
uses two to four rows and covers the special empty dynamic case separately.
In the passing suite, a local constructor can throw in the first row and
a heap constructor in the second. The [D21 archive](tests/differential/d21.rs)
preserves the original strict campaign and its historical checksum
solely for reproducing the discrepancy. The strict `gcc_row_exact` tests
use event tables on cross-row automatic failures. [D21](../DISAGREEMENTS.md)
also records the constant and runtime new-expression controls. A separate
temporary-array shape covers D22.

The [local initialization generator](tests/differential/local_init.rs)
keeps shapes 0–15 in the original domain so the D23 replay still
selects the inferred array bound. The separate `first_writes` property
covers shapes 16–25. It uses exactly representable floating values and
includes an LP64 integer above the 32-bit range. Every new draw must
return the exact singleton under `--all`. The 18 separate diagnostics
run only in Lean.

For the original property every case still checks the fixed interpreter
and all four native results. The two loop shapes (4 and 7) and repeated
class destruction (15) can exceed 500,000 search nodes. They receive
3,000 fuel because the instrumented shape 15 needs over 2,400 steps
even on the fixed path. The node budget stays unchanged. For these shapes,
a partial report must have status 6, the exact `incomplete nodes` header
and just the expected witness. Any other interruption, missing witness or
additional outcome fails the check. The harness reports node cutoffs
separately. They establish no completeness claim. All other shapes
require a complete search.

The [one-off follow-up](../docs/LocalInit.md) gives the ten inputs at
seed 20261218, reductions and complete sets. The [manual example](examples/local_init.rs)
checks one tuple with Lean independently of the bounded Rust comparison.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact first_writes local_initialization local_init_diagnostics exact_outcome_reports --test-threads=1 --nocapture
```

The [in-place initializer cases](tests/differential/inplace.rs) distinguish
designating storage from accessing its value [basic.scope.pdecl], [basic.life].
A callee can retain a pointer to the local that its return value initializes.
Recursion repeats the same declaration up to eight levels deep. Each call
must retain its own destination. Constructors compare an argument with
`this`, read earlier fields through `this`, and use the saved external pointer
to access the result only after construction [class.cdtor]. A failed
constructor destroys the completed guard exactly once [except.ctor].

The ordinary temporary cases test a saved pointer and a write into a
completed aggregate. The two strict `clang_inplace_cleanup` tests cover
a destructor that writes directly into the newly initialized scalar.
They require the post-destruction value [intro.execution], [class.temporary].
See D26 in [the log](../DISAGREEMENTS.md) for the compiler results and replay.

The [member initialization cases](tests/differential/member_phases.rs)
save a pointer or reference to a later class member and defer access to
its fields until that member is live. A later initializer can also read a
completed field inside the same nested aggregate or array [dcl.init.aggr].
The tests call member functions only after all base initializers finish
and first write omitted scalars after their vacuous initialization
[class.base.init], [basic.life]. The Lean-only cases check those boundaries
in the opposite order. See D27 and D29 in [the log](../DISAGREEMENTS.md).

In the constructor control, the temporary from one default member initializer
is destroyed before the next initializer runs [class.base.init]. During
aggregate initialization the temporary survives to the end of the enclosing
full-expression [intro.execution], [class.temporary]. The two strict
`clang_default_member_cleanup` tests preserve this aggregate expectation
for a single object and an array. D28 in [the log](../DISAGREEMENTS.md)
gives the commands and the minimized replay.

The fifteenth member initialization shape covers D31. The inner aggregate
temporary completes first, so its destructor runs last [class.temporary].
The outer and inner destructors append distinct decimal digits to the same
counter. The first digit must belong to the outer object. The strict D28
replay keeps its original 14 shapes.

For [recursive initialization](tests/differential/zero_init.rs), the
passing run uses `-fno-lifetime-dse` only on GCC at `-O2`. This keeps the
zero store that must precede the automatic default constructor under
[dcl.init]/6–8. The other three configurations have no extra flag. The
strict `gcc_zero_lifetime_campaign` runs identical inputs through all
four unmodified configurations. The [fixed reproducer](tests/differential/zero_lifetime.cpp)
avoids the accidental zeros that can mask the compiler discrepancy in
a standalone invocation. See D20 in [the log](../DISAGREEMENTS.md).

The [inheritance cases](tests/differential/bases.rs) distinguish separate
nonvirtual bases from a single shared virtual base [class.mi] using pointer
identity and mutations through references. The order tests log virtual bases,
direct bases, members and the constructor body, then reverse the order for
destruction [class.base.init], [class.dtor]. No offset or address is exposed.
The dispatch cases distinguish implicit overrides, hiding and explicit
qualification [class.virtual]. Each constructor and destructor in a chain of
three classes makes a virtual call, either directly or through an inherited
helper [class.cdtor]. A separate test deletes a derived object through a
virtual base-class destructor [expr.delete].

The [base conversion cases](tests/differential/base_phases.rs) check
[N4861 \[class.cdtor\]/3](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#3).
A derived constructor can pass a direct base's address to that base's own
constructor. For a shared virtual base, a conversion from the complete
object requires every intervening branch to have started construction and
none to have finished destruction. A conversion through an explicitly
selected branch needs only that branch's path. The test keeps a saved
address, checks its identity and observes a later mutation. D32 in
[the log](../DISAGREEMENTS.md) includes reduced examples for both
the legal and premature conversions.

The [scalar replacement generator](tests/differential/placement.rs) uses
a direct mutable local `int`. Its 34 shapes vary aliases, lifetime end,
conversions, side effects, conditional evaluation and throwing
initializers. Defined programs read only independent objects during
the gap. The oracle uses the last completed generation, a saved value
or a separate counter. Address comparisons check only identity. Every
draw and the [retry control](../examples/placement_retry.cpp) also
require an exact singleton in `--all`. Eight shapes cover omitted
initializers, first writes and subsequent replacement. Thirteen
Lean-only diagnostics cover expired or pending lifetimes. Seven more
check reads of live, indeterminate replacements.

The separate [reference property](../examples/placement_reference.cpp)
keeps the original draw sequence stable. Twelve shapes select an owner
through an `int&`, sometimes via another reference or a conditional
lvalue. A changed flag and a counter check that binding occurs once.
Disjoint ranges for the two locals and their replacements expose
selection errors. Cases include a failing nested placement and a retry
through a second name. Every defined draw must have exactly the predicted
singleton outcome in `--all`. Seven lifetime violations and two
indeterminate reads run only in Lean. Reproduce both families with

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact scalar_replacement placement_diagnostics reference_placement reference_placement_diagnostics --test-threads=1 --nocapture
```

The [retained storage property](tests/differential/retained.rs) separates
address designation under [basic.life]/6–7 from access to a former object.
An earlier sibling's destructor checks identity and cleanup order.
The expected counter also detects a second destructor call or a missing
cleanup. In the two array failure shapes a throwing constructor records
its address. Its predecessor must be able to compare that address
during unwinding. See [D33](../DISAGREEMENTS.md#d33--an-address-remains-usable-during-sibling-teardown).

The [floating-point cases](tests/differential/language.rs) assume the target's
IEEE 754 binary32 and binary64 formats with round-to-nearest, ties-to-even
[basic.fundamental], [conv.fp], [conv.fpint]. Rust computes expected finite
results and the generated C++ compares complete object representations
through `__builtin_bit_cast`. One cancellation example checks that a product
rounds before subtraction. The zero case checks both signs and equality.
Quiet NaNs are constructed from bits and tested only by comparisons and
Boolean conversion. No payload propagation is assumed. The positive cases
avoid overflow and zero divisors [expr.mul].

The function templates test which specialization is selected and the effects
of the resulting parameter types [temp.deduct.call], [temp.inst],
[temp.expl.spec]. The constant-expression cases use the compiler intrinsic
`__builtin_is_constant_evaluated()` to distinguish required constant evaluation
from an ordinary runtime call [expr.const], [meta.const.eval]. A constant
expression may mutate a local whose lifetime began during its evaluation.
The rejected sources attempt to modify an earlier local, throw, divide by
zero or call a runtime-only function. GCC and Clang check these inputs with
`-std=c++20 -pedantic-errors -fsyntax-only` and no executable is built.

### Class storage reuse

The [class property](tests/differential/class_placement.rs) exercises 14
shapes, two settings for explicit destruction, an initial bias in 0–63
and tag offsets in 0–8. The 16,128 input tuples never require a result
outside 10–173. Each event of weight `w` updates a counter to `2*n+w`.
A throwing constructor records a unit event. Its incomplete object must
never contribute a destructor event. The oracle computes the result
directly from the intended event order. A failed identity check returns
255. A skipped original destructor has a zero tag and no effects.

Each failure in a defined test is repaired before the scheduled exit.
The 12 Lean-only faults comprise seven invalid accesses and five
destruction violations. Two fixed controls check recovery after a throwing
explicit destructor and the singleton braced order. The parenthesized
version is a separate [strict D1 check](../DISAGREEMENTS.md#does-the-same-discrepancy-occur-in-placement-construction).

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact class_replacement class_placement_diagnostics --test-threads=1 --nocapture
```

The [class reference example](../examples/class_reference.cpp) shows
a retry through another binding. A separate generator has 12 shapes
and 13,824 input tuples. The expected values range from 11 to 174.
The condition may change after binding. The oracle continues to use the
originally selected object and the original declaration order. Cases
include replacing a disjoint object in a constructor argument. Six
invalid accesses and four destruction violations run only in Lean.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact class_reference_placement class_reference_diagnostics --test-threads=1 --nocapture
```

The [nested property](tests/differential/class_member_placement.rs)
uses 12 shapes, two destructor settings, 64 biases and nine tag offsets.
Its 13,824 tuples have expected scores in 23–192. A trace records the
owner, the last member and the first member in order. Throwing shapes
test the completed prefix independently of the final score. Braces keep
the arguments sequenced. Each failed placement has a successful retry.
An omitted original destructor would have no observable effects. The
four bias and tag-offset pairs for each shape are listed in [D63](../DISAGREEMENTS.md#d63--replacing-an-owner-with-class-members).
The 12 separate invalid sources check seven accesses and five destruction
obligations. The fixed [deleted constructor](../examples/deleted_default.cpp)
must leave the selected overload available.

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact class_member_replacement class_member_diagnostics --test-threads=1 --nocapture
```

The [order property](../examples/class_order.cpp) uses the built-in
integer generator on 0–127. Two three-bit fields set the initial values
`x` and `y`. One bit selects parentheses or braces for the second pair.
The first pair consists of independent placement expressions. Its result
must be `10*x + y`. The second pair reads the peer and adds one.
Left first gives `11*y + 12`. Right first gives `11*x + 21`.
The two results are distinct modulo 11, and neither can exceed 98.
Braces allow only the first. The test checks both native compilers
against the permitted set and requires the complete Lean set.
[The full sweep](../DISAGREEMENTS.md#d62--two-permitted-orders-of-replacement-arguments)
also covers every input outside the seeded sample.

Eight [nested controls](tests/differential/tree_order.rs) cross two
initial pairs with two syntaxes and either copying or adding one.
Each starts with a pair of independent replacements. The next pair
reads through an earlier pointer and reference into the other tree.
For increment `d` equal to 0 or 1, the scores are `11*y + 12*d` and
`11*x + 21*d`. The second is available only with parentheses. These
cases run even when `EPHYRA_TESTS=0`. See [D67](../DISAGREEMENTS.md#d67--argument-order-through-a-deep-member).

### Exact sets of outcomes

The [argument-order](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
and [publication](../docs/Concurrency.md) properties, the
[one-past comparisons](https://timsong-cpp.github.io/cppwp/n4861/expr.eq#3)
in `combinations` and the [scalar cases](tests/differential/evaluation_order.rs)
also run `theseus --all --nodes 500000 --fuel 2000`. The [fixed four-call
case](tests/differential/four_calls.cpp) uses one million nodes. The search must
report `complete` and exactly the independently calculated normal results
in any order. A cutoff fails this check even when every expected result
has already appeared. The parser also rejects missing, repeated or
unexpected results, including a diagnostic on a defined source.
Each fixed-policy run and native execution still checks membership
separately. These exact sets are specific to the generated programs.

The scalar oracle computes allowed returns from distinct markers and
forced ordering. For two returned references, both loads can see the
final write or each can see its own. Seeing only the other write in both
loads would require a cycle. An independent read can also see the middle
state of two increments, including when those calls are comma-sequenced.
The ten separate Lean-only cases check the entire set of located faults
and catches. They never pass through the native comparison function.

The four-call test appends one distinct decimal digit to a shared integer in
each function body [intro.execution]. It generates all 24 complete orders,
including orders alternating between the operands of the outer addition.
Reducing the integer modulo 251 leaves 24 distinct exit codes for each set
of digits. The fixed case passes only a reference to each helper and
uses compound assignments to append the digit. This avoids extra choices
inside the helpers while leaving all 24 call schedules observable.
With scalar contexts, the four designations and three additions also
have positions in the evaluation. At 500,000 nodes all 24 results were
visible but jobs remained. One million nodes suffice for a complete search.
The eight generated draws retain two-argument helpers and check membership.

The [library cases](tests/differential/library.rs) bound array lengths by four
[array.overview], [stmt.ranged]. The publication test joins both workers
before returning the observed result [thread.thread.member]. An acquire load
that sees the release store synchronizes with it [atomics.order]. If it sees
the initial zero, the consumer skips the payload read. Relaxing either side
allows an execution with a data race [intro.races]. Only Theseus sees those
inputs, using the policy that observes publication.

The [whole-array generator](tests/differential/whole.rs) varies the
orientation, operator and array bounds across 16 shapes. Six compare
distinct complete start and end addresses. The other ten check fixed
answers for aliases, the same array, interior positions and adjacent
or separated siblings. A complete singleton would miss a permitted
answer in the first group. An extra alternative would fail the second.
The boundary cases discussed in [CWG 2786](https://cplusplus.github.io/CWG/issues/2786.html)
are excluded from this oracle.

The [class exception generator](tests/differential/class_exceptions.rs)
uses simple aggregate or constructor results with no bases. Destructors
update a small integer log with different weights so reversing two
cleanups changes the result. Other shapes check a saved `this`, nested
handlers, failure before or during construction and replacement by a new
exception of the same type. The five fixed cases include two throwing
calls, for which the allowed set is exactly 1 and 2. The separate
`exception_copy_requirement` test invokes both compilers in syntax-only
mode for [D35](../DISAGREEMENTS.md#d35--the-hypothetical-copy-of-a-class-exception).

The [nested call generator](tests/differential/nested_calls.rs) records
each completed function as a distinct base-four digit. The oracle scans
possible exit codes, checks each digit occurs once and tests the required
child-before-parent positions. It never invokes the Lean scheduler.
The ten shapes include two independent chains, three-deep nesting and
different subtraction groupings. A wrong arithmetic result yields 255,
which cannot encode a legal order. See [D36](../DISAGREEMENTS.md#d36--an-independent-call-between-a-child-and-its-parent).

The [union generator](tests/differential/unions.rs) uses one or two
automatic owners with two scalar fields. Only same-type fields can
supply a value directly to a different field of the same owner.
Mixed-type cases use a literal, an intermediate scalar or another
owner. The oracle computes the expected integer independently. An
exception during RHS evaluation preserves the old field. An exception
during temporary destruction follows the store. The negative tests
run exclusively in Lean.

The [conversion cases](tests/differential/converted_calls.rs) independently
predict a captured pointer's destination from the final array, or encode
an integer argument and the final variable in different decimal digits.
Both helpers advance a pointer at most twice in total in a three-element
array. The integral conversion uses small negative integers and recovers
their magnitudes with unsigned subtraction. Controls put the calls in
different parameters of one outer call. Only two orders are legal there.
See [D37](../DISAGREEMENTS.md#d37--the-load-between-two-function-bodies).

[Reference members](tests/differential/extended.rs) exercise 22 shapes.
They record destruction in a bounded counter, inspect live referents and
use only the independent counter after the binding expires. An exception
before completion leaves all cleanup in the initializer. A later throw
leaves the completed owner. Three Lean-only checks use expired aliases.
[D39 and D40](../DISAGREEMENTS.md#d39--destruction-order-of-a-named-aggregate-and-its-referent)
retain the strict named and exceptional cleanup cases.

[Same-type prvalues](tests/differential/prvalues.rs) use a destructor log
and record its value immediately after the declaration. They never read
a possibly expired reference. Twenty ordinary shapes run against both
compilers. The separate `prvalue_results_lean_only` check covers 18 disputed
shapes with two selections in both Lean modes. These 36 programs stay
outside the differential and trace totals. [D41 and D42](../DISAGREEMENTS.md#d41--same-type-aggregate-prvalues-lost-a-reference-member-lifetime)
provide the two strict comparisons.

[Glvalue selection](tests/differential/glvalues.rs) checks 18 shapes.
A bounded counter separates destruction at declaration end, destruction
at the end of the reference's block and destruction of an older local.
Both the address identity and the unselected branch matter. Four
dangling controls are interpreted only in Lean. [D44 and D45](../DISAGREEMENTS.md#d44--a-reversed-array-subscript-followed-by-member-access)
give the strict comparisons for reversed indexing and adding zero.

The [parenthesized initialization generator](tests/differential/parens.rs)
covers 24 shapes. It separates increments into ordered initializer
clauses and observes only live state or destructor effects. Fractional
inputs are exactly representable and in range. The two-element log
distinguishes reverse destruction on failure from normal exit. The fixed
constructor control permits two argument orders. The matching aggregate
admits one. Multi-expression arrays apply [CWG 2708](https://cplusplus.github.io/CWG/issues/2708.html).
The [four strict comparisons](../DISAGREEMENTS.md#d46--an-omitted-class-element-in-a-parenthesized-aggregate)
stay separate from the generated inputs.

The [dynamic array generator](tests/differential/dynamic_arrays.rs)
varies 19 shapes, the initializer form, the bound and the values.
The bound counts outer elements. Logs distinguish normal deletion,
failure in an explicit element, and failure in an omitted suffix.
A scalar input can throw during the second initializer. Empty arrays
are deleted without a read. A throwing constructor guards against
accidental initialization of a zero-length outer array of rank two to
four. The native property uses small valid
bounds. [Five strict reductions](../DISAGREEMENTS.md#d50--an-invalid-length-precedes-the-initializer)
cover the compiler disagreements separately. Negative bounds stay in Lean.

The [rollback cases](tests/differential/rollback.rs) append independent
destructor tags in base ten or base four. The expected sequence puts
a pending temporary first, completed elements in reverse order next,
then the extended referents in reverse order. Only the three uncontroversial
controls count toward the differential total. The [strict reduction](../DISAGREEMENTS.md#d54--an-element-outlives-its-referent-during-rollback)
compares a completed element and its referent when the next clause throws.

Run the tests that exercise exact sets and the Lean-only fault checks with

```sh
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact queue_traces reverse_slices dynamic_inventory unique_transfers list_traces mini_growth tracked_moves nested_rollback_orders exact_lifetime_histories evaluation_orders evaluation_order_faults argument_order class_argument_orders combinations call_schedules publication whole_array_comparisons class_exception_lifetimes nested_call_orders union_lifetimes converted_call_orders extended_lifetimes prvalue_lifetimes glvalue_lifetimes paren_lifetimes dynamic_arrays array_rollback_controls scalar_replacement reference_placement class_replacement class_reference_placement class_member_replacement local_initialization first_writes --test-threads=1 --nocapture
```

The `Lean exact outcome sets` lines count successful comparisons. With
the default seed and an empty regression directory, these tests
check 66 evaluation-order cases, 8 argument orders, 41 class replacement orders, 5 one-past comparisons, 1 four-call case,
8 publication cases, 64 whole-array comparisons, 70 class exception
programs, 65 nested call cases, 67 union cases, 67 conversion cases,
67 recursive lifetime cases, 65 prvalue cases, 68 glvalue cases, 70 parenthesized
initializations, 66 dynamic arrays, three rollback controls, 65 scalar
placements, 64 placements through references, 66 direct class replacements,
64 class replacements through references, 65 nested replacements, 54 local initializations,
64 first writes, 27 nested rollbacks, one runtime row-bound control, 17
slice, four queue, nine dynamic inventory, eleven unique ownership and
four list cases. The 1,316 exact sets and 126 incomplete node searches from this selection reuse
the defined sources above.

### Traces and coverage

Each run prints counts from the child's Lean `--trace` output. Counts include
replays and shrink attempts. Measure a clean passing run when comparing
coverage. For example, literal returns skipped the normal scope exit path,
so the `fallthrough` generator produces nested empty scopes. The first combined
run missed `brk` and `promote`, so `exit_cleanup` checks that cleanup runs after
the last statement before the break and before control leaves the loop.
Constructor-only tests left `aggregate` uncovered. The aggregate property
now asserts that this transition occurred.

## Module builds

The [module tests](tests/differential/modules.rs) write one interface and one
importer. Each compiler and optimization level gets a private temporary build
directory so GCC's `gcm.cache` and Clang's PCM files cannot leak across runs.
For example, with the source files in the current directory, use these
commands in a fresh directory for each optimization level.

```sh
opt=-O0  # repeat with -O2
g++ -std=c++20 "$opt" -fmodules-ts -x c++ -c counter.cppm -o counter.o
g++ -std=c++20 "$opt" -fmodules-ts main.cpp counter.o -o gcc-run
clang++-22 -std=c++20 "$opt" --precompile counter.cppm -o counter.pcm
clang++-22 -std=c++20 "$opt" -fmodule-file=counter=counter.pcm main.cpp counter.pcm -o clang-run
"$THESEUS" --trace --module counter.cppm main.cpp
```

The importer uses an exported type, function and optional integer. Where
both units have ordered dynamic initialization, the module initializes its
integer before the importer increments it [module.import], [basic.start.dynamic].
The negative tests build the interface first and require the importer to be
rejected at `-O0 -fsyntax-only`. They never link or run it.

Two namespace-scope functions explicitly declared `static` in separate units
have distinct identities [basic.link]. The normal property calls the exported
wrapper and checks the module-local result. It also covers the reference to
an imported integer that Clang records in the array initializer's
`array_filler`. The [strict Clang reproducer](tests/differential/clang_modules)
calls the wrapper and then the importer's private function. It requires the
importer's result of 1. Clang 22.1.2 instead emits 2 at both optimization
levels. Run this test separately to detect when the compiler behavior changes.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential clang_module_linkage -- --ignored --exact --nocapture
```

[D65](../DISAGREEMENTS.md#d65--a-temporary-throws-after-construction)
keeps three strict reductions of a throwing argument temporary. The
regular CLI and exploration tests require 1 for the local and member
cases and 23 after replacement and retry. The strict native checks keep
those values and currently fail. A [second exception](../DISAGREEMENTS.md#d66--a-second-exception-escapes-cleanup)
escaping during unwinding is a separate termination outcome. The harness
checks four such sources only in Lean. It compares the locally caught
control on all four native configurations.

```sh
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential temporary_throw -- --ignored --test-threads=1 --nocapture
```

## Seeding and replay

```sh
EPHYRA_TESTS=64 EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential returns -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential returns -- --exact --nocapture
EPHYRA_REPLAY=20261218:43 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential recursive_zero_initialization -- --exact --nocapture
EPHYRA_REPLAY=20261218:2 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential large_array_copies -- --exact --nocapture
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential member_array_lifetimes -- --exact --nocapture
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential local_initialization -- --exact --nocapture
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential reference_placement -- --exact --nocapture
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_replacement -- --exact --nocapture
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_reference_placement -- --exact --nocapture
EPHYRA_REPLAY=20261218:56 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_member_replacement -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_argument_orders -- --exact --nocapture
EPHYRA_REPLAY=20261218:31 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential class_argument_orders -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential base_initialization_phases -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential standard_arrays -- --exact --nocapture
EPHYRA_REPLAY=20261218:1 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential throwing_destructors -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential module_internal_linkage -- --exact --nocapture
EPHYRA_REPLAY=20261218:2 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential module_internal_linkage -- --exact --nocapture
```

The class order replays select 27 (parentheses) and 81 (braces).
Both reference placement replays select `(8, 45, 4, false)`. The scalar
case retries through a second reference. The class case throws during
argument evaluation and retries through the original owner. The direct
class replay selects `(10, 45, 4, false)` and rebinds a reference member.
The nested member replay selects `(8, 45, 4, false)`. The last member
throws, so only the first member runs before the handler retries.
Use the failing property name and the reported seed and iteration for
a new failure. Setting the random draw count to zero still runs the replay.
The report lists the replay separately from the count of new random tests.
Keep the same generator revision and settings. Ephyra also remembers failures
under `fuzz/.ephyra/regressions/`. The harness distinguishes up to eight
failure signatures per ordinary property, keyed by template and failing implementation.
The strict prefix regression stops after its first failure. A 180-second timeout
limits repeated failures in a property. Set `EPHYRA_TIMEOUT_MS` for longer runs.
Use `EPHYRA_FAILURES` to change the number of failure signatures. Preserve a minimized source as
a plain regression and enter the findings in [DISAGREEMENTS.md](../DISAGREEMENTS.md).
The strict GCC prefix-increment checks are separated from the ordinary passing
suite and have their own reproduction command there.

## Trace coverage

Capture both streams from a passing run, then compare the aggregated trace
labels with the constructors of `Step`. Only the fixed runs emit trace
labels. The script reports alternative rules separately and excludes
their executions during outcome enumeration from the counts.

```sh
log=$(mktemp)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --nocapture --test-threads=1 >"$log" 2>&1 && python3 fuzz/coverage.py "$log"
```

To compare the recorded counts, use the documented seed, toolchain
and empty replay directory. The full log includes the CLI checks.

```sh
log=$(mktemp)
EPHYRA_SEED=20261218 scripts/check.sh --fuzz >"$log" 2>&1 && python3 fuzz/coverage.py --check "$log"
```

The checker compares the full rule table and measured totals with
[COVERAGE.md](../COVERAGE.md). It counts Ephyra draws in the final Rust
run, excluding generator checks. Each defined program reaches `finish`
once in fixed mode, so subtracting the generated draws gives the number
of fixed cases. Separate checks cover diagnostic counts, complete sets,
node cutoffs, Rust test totals, the source guard counts and the distinct
theorem names in `tests/Audit.lean`. The axiom audit itself still runs in
`scripts/check.sh`. The differential-only log printed by that script
works too, omitting frontend and CLI counts. For another seed or a
focused property, omit `--check` to print its own table.

[The checker regression](../tests/coverage_check.py) uses an isolated
fixture with both kinds of log. It verifies that changing a count or
truncating the differential run fails the comparison.

## Deductive verification development campaigns

Run these explicitly after a build. They retain individual logs and
distinguish the checked judgment from execution evidence.

* [Linked scalar effects and client growth](EffectClients.md)
* [Framed writes through a borrow](Borrowed.md)
* [Subranges and repeated loops](RangeProofs.md)
* [Guarded concurrent operations](ScopedClients.md)

### Checking generated comparison evidence

The [scalar report](../fuzz/scalar_report.py) checks the four scalar and
counted families together. The [launch report](../fuzz/launch_report.py)
checks one reverse, search or FIFO campaign directory. From the checkout
used for the run, build the original Ephyra selector and invoke the report
explicitly. Pass the retained directory printed by each driver.

```sh
cargo build --manifest-path fuzz/Cargo.toml --locked --example proofs
python3 -B fuzz/scalar_report.py --complete "$scalar"
python3 -B fuzz/launch_report.py --complete --family reverse "$reverse"
python3 -B fuzz/launch_report.py --complete --family search "$search"
python3 -B fuzz/launch_report.py --complete --family fifo "$fifo"
```

Omit `--complete` to check a single selected point or a new draw.
For `--direct` campaigns supply the original `--seed` and `--tests`,
plus `--replay SEED:INDEX` when present. The input list alone cannot
distinguish a replay at index zero from a first draw. The scalar driver
records these settings in the summary.

The validators regenerate inputs, predictions and source structures,
re-import the exact source in fresh scratch space, compare generated
Lean files and check the retained proof results, commands and paired
controls. The launch report checks the recorded kernel replay roots.
These are evidence checks. Run fresh kernel replay separately. The
FIFO report counts a complete search only when both scripts have one
operation. It checks the scheduled histories separately on every row.

### Combined comparison

The [campaign](framework_campaign.py) runs six drivers serially. It checks
each result independently, then compares the union of family, draw, origin,
source, specification and shape against the [frozen manifest](../verification/draws.tsv).
One pilot uses a single recorded draw from each of 16 families.

```sh
work=$(mktemp -d)
export THESEUS="$PWD/.lake/build/bin/theseus" LEAN_NUM_THREADS=1
export CXX=g++ CLANGXX=clang++-22
python3 -uB fuzz/framework_campaign.py run "$work/pilot" --frozen --point 20261218:0
python3 -uB fuzz/framework_campaign.py check "$work/pilot" --frozen --point 20261218:0
```

The full frozen run and its independent check passed at `de3720a0`.
The fresh seed below remains reserved for clean acceptance.
Keep the original checkout, CLI and campaign directory available for
reimport. Choose a new directory for each run.

```sh
python3 -uB fuzz/framework_campaign.py run "$work/comparison" --frozen
python3 -uB fuzz/framework_campaign.py check "$work/comparison" --frozen
python3 -uB fuzz/framework_campaign.py run "$work/new" --seed 71849361 --tests 6
python3 -uB fuzz/framework_campaign.py check "$work/new" --seed 71849361 --tests 6
```

Each group contains its own evidence directory, command record, log
and checked report. See the [scalar proofs](../docs/Framework.md#a-counted-callback-and-a-framed-caller),
[Guard](GuardComparison.md), [Reverse](RangeProofs.md), [Search](SearchClients.md),
[FIFO](FifoClients.md) and [eight selected families](SelectedClients.md).
For [kernel replay](../docs/GeneratedReplay.md) use the unique child
directory under each group. The check mode compares regenerated reports
with the retained files. It does not rerun the proof search.

The isolated development run took 2 h 46 min 03 s and its check took
13 min 29 s (maximum RSS 7,952,008 and 663,708 KiB). Other jobs were
running on the host. These times measure the whole campaign, including
imports, observations and controls. The 309 rows span 308 source hashes
and 138 normalized shapes.

| Driver | Rows | Automatic clients | Automatic bodies | Assisted bodies | Native | Controls | Audit reports |
|---|---:|---:|---:|---:|---:|---:|---:|
| FIFO | 21 | 21 | 0 | 0 | 84 | 57 | 412 |
| Guard | 17 | 17 | 0 | 17 | 68 | 51 | 255 |
| Reverse | 20 | 20 | 0 | 20 | 80 | 52 | 200 |
| Scalar | 71 | 71 | 71 | 0 | 284 | 24 | 613 |
| Search | 23 | 23 | 0 | 0 | 92 | 110 | 299 |
| Selected | 157 | 97 | 0 | 0 | 628 | 172 | 1288 |
| Total | 309 | 249 | 71 | 37 | 1236 | 466 | 3067 |

The full denominator is 309 rows. Three assisted families account for 60
rows. Of 71 top-level scalar body attempts, 19 take an explicit invariant
and require separate callback proofs. Guard and Reverse have assisted
body proofs. Additional release proofs are a separate count. Repeated
instantiations and aliases of one provider do not count as new body
algorithms. `report.json` preserves all per-case records including
source overlap with launch. A driver failure leaves its evidence in place,
records the group in `failures.json` and fails the combined run. Recheck
the original planned set after fixing the cause. For a single-family edge
use the corresponding driver directly.

The checker reconstructs proof classes from each driver and family,
then compares the per-row evidence with the group totals. Swapping
an assisted caller and an automatic one fails even if the counts match.
For the frozen corpus, `searches` distinguishes 210 depth-first and 78
coalesced sequential comparisons from 21 FIFO comparisons. Four FIFO
searches finish exhaustively. The scheduled checks exercise 34 histories.
`elapsed_by_family_s` reports the per-case mean, median, nearest-rank
95th percentile, maximum and slowest replay points. Timers cover different
amounts of driver setup work. Use the matched proof measurements for
comparisons of elaboration time.

### Integer locals and scope exit

The [mixed locals campaign](MixedLocals.md) combines a signed integer
with two ownership interfaces. It checks both declaration orders and
the allocation projection in an independent witness.

### Short-circuit owners and the traversal budget

The [gated owner campaign](automatic_owner.py) uses the same public
`cpp_client` invocation as the simpler owners. Its [two control-flow
families](../docs/Framework.md#short-circuit-tests-on-live-objects)
have different reads, updates and destruction orders.

For the list, the original depth-first pilot at `71025907:0` passed.
The subsequent six-case run completed five cases. Boundary 3
(shape 3, initial 5, delta 2) stopped before elaboration. The same
happened for `71026023:0` (shape 3, initial 26, delta 5). The model
reported `incomplete nodes`, with observations 11 and 41 respectively.
Each fixed run and all four native observations agreed. Both inputs
stay in the denominator.

Setting both numbers to zero retains the failure with exactly the same
operation sequence. Removing the second reversal or the first short-circuit
guard allows that reduced search to finish. The first command below
deliberately exits with `inconclusive search`. The second runs the
repaired comparison. Both use 100,000,000 nodes and fuel 2000.

```sh
python3 -Bu fuzz/automatic_owner.py --family list --variant gated --reduced --unmerged
python3 -Bu fuzz/automatic_owner.py --family list --variant gated --reduced
```

The new gated list campaign chooses [equal-state merging](../Theseus/Coalesce.lean)
before execution on every row and logs `coalesced`. The launch campaign
still uses its original traversal. The proof over all modeled choices,
the build of the independent outcome and the check of exact allocation
identities have unchanged premises. Use the following replay and fresh draw
in addition to the paired comparison above.

```sh
EPHYRA_REPLAY=71026023:0 EPHYRA_SEED=71026137 EPHYRA_TESTS=1 \
  python3 -Bu fuzz/automatic_owner.py --family list --variant gated
```
