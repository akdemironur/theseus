# Differential properties

These tests use the [Ephyra generator and runner](https://github.com/datadog-labs/ephyra)
following its [startup guide](https://github.com/datadog-labs/ephyra/blob/main/STARTUP.md).
The C++20 rules determine the oracle. Clause references use [draft N4861](https://isocpp.org/files/papers/N4861.pdf). Each defined source goes to Theseus, GCC
and Clang. Both native compilers run at `-std=c++20 -O0` and `-std=c++20 -O2`.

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

Use Rust 1.88 or later, GNU `timeout`, GCC and Clang on x86-64 Linux. From
the repository root, run

```sh
lake build
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential generator
EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential __ephyra_check -- --ignored --nocapture
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --test-threads=1 --nocapture
```

The first Rust command runs `check_generator` and `check_shrinker` on 4,096
draws each per generator. The second runs the same macro-generated tests
used by `ephyra check`, including shrink chains and mutations. No CLI install
is needed. The 256 distinct return values form the entire literal domain.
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

## Properties and limits

A clean default run checks 544 generated programs and 19 fixed scalar cases,
for 563 defined cases and 2,252 native executions. It also checks 30 separate
undefined-behavior diagnostics and five termination outcomes. These totals
exclude generator self-checks, remembered regressions and the explicitly
invoked GCC reproductions.

| Test | Default draws | Scope |
| --- | ---: | --- |
| `returns` | 16 | Literal returns from 0 through 255 |
| `fallthrough` | 8 | Normal scope exits and implicit zero return |
| `scalars` | 64 | Value/reference parameters, shadowing, recursion, loops, comparisons, assignments, integer operations, conversions and short circuits |
| `scalar_sweep` | 19 fixed | One case per scalar template, including the while loop missed by the first 64 random draws |
| `assignments` | 16 | Up to ten independently chosen integer operations on a 32-bit unsigned variable |
| `argument_order` | 8 | Each result checked against both legal argument orders |
| `exit_cleanup` | 8 | A loop exits via `break` after initializing a local from a same-type prvalue |
| `pointers` | 24 | Arrays, identity, mutation, dynamic storage, pointer to unsigned long and back |
| `objects` | 24 | Constructors, member access, copy, move, destructor order and temporary cleanup |
| `combinations` | 24 | Aliasing across scopes, method calls from recursive functions, dynamic arrays, pointer casts in functions and unspecified pointer equality |
| `heap_cleanup` | 8 | One dynamically allocated record and cleanup at delete |
| `indirect_reference` | 8 | Bind a returned reference before destroying its argument temporary, with no later access |
| `member_initializers` | 8 | A default member initializer reads an earlier member |
| `member_layout` | 8 | Equality at adjacent and separated scalar members, ordering within one record |
| `nested_members` | 64 | Member initialization, identity, implicit copy and move, cleanup after return, loop exits, temporaries and delete |
| `expired_members` | 3 fixed | Lean-only reads of a member or its scalar after owner cleanup |
| `record_arrays` | 64 | Automatic and heap arrays, array decay and pointer identity, default and partial lists, construction and destruction order |
| `array_diagnostics` | 5 fixed | Lean-only checks for expired elements, bounds violations and incorrect delete |
| `partial_construction` | 64 | Unwinding partially built members and arrays, handler selection, nested catches, exception identity and rethrow |
| `exception_diagnostics` | 3 fixed | Lean-only reads through pointers to an unwound local, an expired exception object and a destroyed member |
| `termination` | 5 fixed | Lean-only checks for uncaught throw, invalid rethrow, non-throwing function and destructor, and a second throw during cleanup |
| `base_conversions` | 64 | Pointer and reference conversions, repeated and shared bases, initializer order, unwinding, copying and moving |
| `base_diagnostics` | 3 fixed | Lean-only checks for expired base objects and deletion through a nonvirtual base |
| `virtual_dispatch` | 64 | Final overriders, hidden and qualified calls, construction and destruction phases, virtual deletion |
| `dispatch_diagnostics` | 2 fixed | Lean-only calls through expired base pointers and references |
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

The [lifetime cases](tests/differential/lifetimes.rs) encode construction and
destruction order in a bounded counter. A member initialized earlier in its
declaration list must run first even when its constructor appears last in the
initializer list [class.base.init]. The containing destructor runs before its
members, which are destroyed in reverse order [class.dtor]. A reference member
does not own its referent. The array cases use at most three elements and
distinguish initialization in increasing index order from cleanup in reverse.
Only the final observation is reduced modulo 251. All intermediate counters
fit in signed `int`. At seed 20261218 the first 48 draws missed the alias
and array identity templates. Each 64-draw lifetime run reaches all twelve shapes.

When construction throws, only completed subobjects are destroyed, in reverse
order [except.ctor]. The counter records entry to the failing constructor and
the destruction of each completed sibling. The same rule applies to local
objects and dynamic allocations. Rethrowing preserves the exception object
[expr.throw]. A handler taking `int&` can modify it, while changes to a by-value
copy leave the original unchanged [except.handle]. The tests also cover a
rethrow from a called function and restoration of the active exception after
a nested handler returns. The five `termination` tests check exit status 5 and
the CLI's reason for calling `std::terminate` [except.terminate]. They never
run a native executable.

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

Each run prints counts from the child's Lean `--trace` output. Counts include
replays and shrink attempts. Measure a clean passing run when comparing
coverage. For example, literal returns skipped the normal scope exit path,
so the `fallthrough` generator produces nested empty scopes. The first combined
run missed `brk` and `promote`, so `exit_cleanup` checks that cleanup runs after
the last statement before the break and before control leaves the loop.

## Seeding and replay

```sh
EPHYRA_TESTS=64 EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential returns -- --exact --nocapture
EPHYRA_REPLAY=20261218:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential returns -- --exact --nocapture
```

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
labels with the constructors of `Step`. The script reports the alternative
rules separately because the CLI executes the fixed policy.

```sh
log=$(mktemp)
cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --nocapture --test-threads=1 >"$log" 2>&1 && python3 fuzz/coverage.py "$log"
```
