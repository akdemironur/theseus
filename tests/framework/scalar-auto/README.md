# From a contract to a checked read-only loop

[Automatic.lean](Automatic.lean) uses the two ordinary definitions in
[search.cpp](../scalar/search.cpp). The command selects the imported
definition by its ABI name. Only selection uses that name. Both contracts
fix the same memory policy by choosing `cpp_readonly`.

```lean
cpp_readonly program "_Z11count_equalPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.count k)
```

`xs` is the live input slice and `k` is the other integer. A count can use
any input order. For `lower_bound` the author adds nondecreasing order to
the domain and requests the first matching index.

```lean
cpp_readonly program "_Z11lower_boundPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
  ensures (fun xs k => xs.findIdx (fun x => decide (k ≤ x)))
```

The first matching index is the first equal element if present, the first
larger one otherwise, or the length if all elements are smaller. Both
answers are zero on an empty view. The user supplies no loop annotation,
proof body, local lemma or tactic hint. Use the imports and opens in `Automatic.lean` and a fresh
namespace per command. Additional opens that shadow `Loop` or `Layout`
can prevent elaboration. Each produces `selected`, `allowed`, `objective`, `layout`,
`spec`, `inferred` and `correct`. The last declaration proves the
operational contract on the selected program.

## What the framework infers

1. [ScalarFlow](../../../Theseus/Framework/ScalarFlow.lean) reads the
   signature, initializers, guard, assignments, branches and return.
   It takes the pointer from its type, traces the upper bound back to an
   integer parameter, and assigns the remaining parameter to the key.
   It retains declaration order, counts temporary slots and substitutes
   local updates along each path. No C++ execution samples are used.
2. [ScalarInfer](../../../Theseus/Framework/ScalarInfer.lean) proposes
   natural-number coordinates for indices and counts. Seeded minima
   and maxima use a signed accumulator. If the returned
   local is a bound, the proposed interval encloses the requested answer.
   Otherwise it puts the objective on the consumed elements in the
   accumulator slot. These form a prefix when the upper bound is fixed.
   If a branch changes the upper bound, the proposal uses
   `xs.take lo ++ xs.drop hi` instead. The difference of the guard bounds gives a candidate
   rank. The two instances give `lo ≤ answer ≤ hi ≤ size` with rank
   `hi - lo` and `count = (xs.take i).count k` with `i ≤ size` and rank
   `size - i`. The latter equality is encoded in the locals.
3. For each candidate Lean checks entry, guard evaluation, every path,
   the next locals, strict decrease and exit. The generated proof uses
   [ScalarLaws](../../../Theseus/Framework/ScalarLaws.lean) for counts,
   monotone predicates and signed division of a bounded nonnegative
   difference. [ScalarSearch](../../../Theseus/Framework/ScalarSearch.lean)
   checks linear scans, including short-circuit guards, and
   [ScalarSuffix](../../../Theseus/Framework/ScalarSuffix.lean) relates
   each prefix to the distance since the last match or its endpoint.
   It also supplies the `List.any` and `List.all` update rules. A flag
   can remain unchanged or switch to a fixed value. Its bound is one,
   including on an empty prefix where the universal test is true.
   [ScalarRunLength](../../../Theseus/Framework/ScalarRunLength.lean)
   proves that the longest matching suffix across all prefixes gives the
   length of the longest contiguous run. For adjacent comparisons,
   the objective on two elements recovers the predicate. At index zero
   both lengths become one without a read. Each later step extends
   the current run or resets it to one, then preserves or improves
   the maximum. `longestPairRun_spec` relates that maximum to contiguous
   slices of the original list.
   [ScalarWindow](../../../Theseus/Framework/ScalarWindow.lean) relates
   a rolling total to all contiguous intervals of a given width. Its
   prefix laws distinguish filling the first window, recording its sum
   and sliding one position. Removing the outgoing element has its own
   range obligation before adding the incoming element. `windowRank`
   proves the first and last optimal starts for each direction.
   A sum query returns the value recovered by `windowStartBest`.
   An index query keeps that value as an additional local. The
   `windowIndexPrefixStep` law updates the signed start, beginning
   with −1 until a full window exists.
   [ScalarDistance](../../../Theseus/Framework/ScalarDistance.lean)
   covers sums of absolute differences. With a fixed target, every
   term uses the key. For total variation, a separate local holds
   the previous reading. Nonnegative increments allow the last total
   to bound each subtraction as well as each partial sum.
   [ScalarExcursion](../../../Theseus/Framework/ScalarExcursion.lean)
   checks a largest rise or drop against every chronologically ordered
   pair of readings. A new low or high may bypass subtraction. For each
   other reading the planner checks the exact signed difference before
   comparing it with the best so far.
   [ScalarSubarray](../../../Theseus/Framework/ScalarSubarray.lean)
   relates each running sum after a restart to the best nonempty suffix.
   The planner checks the sign test, the addition and the selection
   independently. A reset after addition stores the suffix clamped at
   zero. The proof checks the raw addition before applying this clamp.
   A branch that reloads the current element uses the same recurrence
   as zeroing the suffix before adding. Initializing both locals from the first element
   requires a nonempty domain. Starting at zero admits the empty interval.
   The overall optimum is an actual interval sum in either case.
   [ScalarExtrema](../../../Theseus/Framework/ScalarExtrema.lean) proves
   the prefix update for a fold and shows that seeded minima and maxima
   fit a signed integer when the seed and all elements fit. For an
   initial read of `p[0]`, the proof uses a nonempty premise and shows
   that the value occurs in the input. A loop tracking the index itself
   uses `argIndexInside` to establish the extra read at `p[best]`.
   `argIndex_spec` proves optimality and the requested tie rule together.
   In [record counters](../../../examples/terminal/records/records.cpp)
   an update can preserve the prior record. The planner uses a prefix
   minimum or maximum for that local. The generated `recordObjective`
   connects the public scan to `recordStep`, so the proof has to check
   both the new record and the count on each branch. `recordStep_iff`
   compares the current reading with the key and every earlier reading.
   Ordered addition and multiplication use the result of each prefix in `List.scanl` to check
   the intermediate arithmetic, including when later terms cancel.
   For [balance extrema](../../../examples/terminal/balances/balances.cpp)
   the planner keeps the prefix sum in one local and its extremum in
   another. `balanceStep` checks their updates together. The opening
   balance is always a candidate, including at prefix zero.
   A conditional addition starts at zero. The planner proves the
   prefix recurrence under each branch condition before using its
   range fact to discharge the checked addition. The comparison may
   differ on zero because contributing zero leaves the total unchanged.
   [ScalarFor](../../../Theseus/Framework/ScalarFor.lean) checks the
   loop body and increment in execution order. Each continuing path
   must decrease the rank by the end of the increment.
   The arithmetic tactic `omega` discharges linear facts
   including bounds on the midpoint and increments. The original
   [execution rules](../../../Theseus/Framework/ScalarRead.lean)
   still require proofs for the actual reads and operations.

The [two-ended count](../../../examples/terminal/search/discovery/ends/search.cpp)
consumes the left element on a hit and the right element on a miss.
Run `python3 -B examples/terminal/search/discovery/run.py --target ends`
from the repository root. It first proves a conservation law about the
unread window, then replays the same contract with the counting script
alone. [Edit controls](../../interface/ends.py) also check a strict
inequality, a different choice of endpoint, a flipped test, a stalled
branch and an out-of-bounds index.

The operational result is a finite silent segment for every admitted
call, returning a representable `int` and preserving all existing blocks.
The model needs runtime memory, a valid base block index, a live slice of
`size` integers and room for the temporary blocks, including parameters.
The computed costs are six for search and five for counting. The caller
recovers the slice and its frame. An empty view permits null. Argument
expressions must satisfy the common memory-preserving read rules. The
[manual interface](../scalar/README.md) explains evaluation orders,
temporary retirement and the trusted translation boundary.

## Where it applies

This procedure currently targets one pointer to integers and one or two by-value
integer parameters in any order, integer locals, one `while` or `for` loop
and a final return of a local or an early return with a fallback.
The guard compares two bounds strictly. A linear
scan can follow that comparison with `&&` and a test of the current
element. Both this test and branch conditions can use `!`, `&&` and
`||` on comparisons whose reads are safe at the current index. The machine
executes each right operand only on its short-circuit path. For first-hit
search, the planner retains the source test and proves it equivalent to a
miss under the index bound. See the [range search regression](../../terminal/range_search.py)
for two different guards and an incorrect endpoint. The same test
infers a negative threshold from examples and checks the minimum
signed integer. Constant folding only proposes a comparison operand.
Each unary minus, addition and subtraction in the source needs a
checked integer read. Induction coordinates remain natural numbers.

For a loop with just the index bound as its guard, a leading
`if (hit) break;` supplies the positive test. [ScalarSearch](../../../Theseus/Framework/ScalarSearch.lean)
checks the bounds before reading, executes the machine's two scope exits
on a hit and runs the rest of the body and the increment on a miss.
The [break regression](../../terminal/break_search.py) covers both loop forms
and an inverted exit condition. The rule requires a single break in the
first branch and no `else`.

[ScalarStops](../../../Theseus/Framework/ScalarStops.lean) handles a leading
conditional return in a scan with one zero-based cursor. `Stops.run`
checks the bounds before reading the element. The stopping index is
the first matching index for existence and search, or the first failing
index for a universal check. A miss must advance by one. A hit evaluates
the result in scope and unwinds the actual continuation. The fallback
is checked separately on exhaustion. The [early return test](../../terminal/early_return.py)
covers length and flag results. The [signed index test](../../terminal/index_where.py)
covers −1 on a miss and verifies a refutation after a fallback edit.

[First crossings](../../terminal/crossing.py) use `Stops.after` to execute
the addition before the return test. A zero-initialized local holds the
sum of the first `j` inputs at loop entry and the sum through index `j`
at the comparison. The addition must fit on both hits and misses. After
a hit, `prefixExtend` proves that appending more readings preserves the
answer and the list of totals checked for overflow.

[First-window search](../../terminal/window_first.py) runs the fill or slide
before the return test. [ScalarWindowSearch](../../../Theseus/Framework/ScalarWindowSearch.lean)
connects a hit at cursor `i` with the first matching start `i+1-width`.
Every executed eviction and addition has its own signed bound, including
the update that triggers a return. After a hit, `windowExtend` proves that
both the returned start and the last visited index survive any extension.

[Adjacent search](../../terminal/adjacent.py) starts the cursor at one.
`AdjacentStops.run` instantiates the same induction on `xs.zip xs.tail`.
At logical position `j` the cursor equals `j+1`. The proof checks both
array reads and the original comparison. Returning `j` identifies the
pair and returning `j+1` identifies the second element. On exhaustion
the expected result is the input length, even when the cursor starts
beyond the empty slice. A two-parameter layout uses three private slots
including the cursor.

For [unseeded pair counts](../../terminal/pair_counts.py), the invariant
bounds the cursor between 1 and `max 1 xs.length`. Its count is the
objective on `xs.take i`. The initial prefix contains at most one
element and advancing introduces precisely the pair at `i-1` and `i`.
The same `takeAdjacent` lemma relates the longest ordered prefix to
its first violation.

[ScalarSuffix](../../../Theseus/Framework/ScalarSuffix.lean) also handles a
saved index initialized to −1. `lastIndexStep` checks that each matching
element replaces the saved value with the current index and every miss
preserves it. The invariant converts the exclusive endpoint to a signed
integer before subtraction. See the [last index test](../../terminal/last_index.py).

For [transition counts](../../../examples/terminal/transitions), a local
initialized from the scalar argument and overwritten by the current
element suggests the predecessor `(xs.take i).getLastD key`.
`previousStep` checks the overwrite. `transitionStep` checks the
conditional increment against the zipped pairs on every path.
Only the index remains as an induction coordinate.

The procedure proposes one candidate
using the rules above. The supported arithmetic, tests, prefix and
partition laws are deliberately limited. The syntax analysis uses fuel
128 and permits at most 256 paths. These bounds limit proof construction.
The checked rank covers every valid length, independently of these limits.
A bare length parameter in a branch comparison is outside the present
operand mapping. Unsupported shapes or unresolved proof goals can reject
a valid program.
The lower-level framework still supports other layouts and manual proofs.

[OtherLoops.lean](OtherLoops.lean) verifies [three variations](variants.cpp)
with the pointer second, third and first. They count values below a cutoff,
locate the first strictly greater value with reversed branch roles, and
return the length without reading an element. [ThreePaths.lean](ThreePaths.lean)
counts unequal values in [nested branches](distinct.cpp) using two ordered
comparisons and a reversed guard. The [source inventory](../../../verification/deterministic/scalar-cost/README.md)
separates the two original proofs, shared additions and generated text.

## Check the results

With the project's pinned toolchain, installed dependencies, Clang 22
and existing build targets `theseus`, `Theseus.Framework.RangeMode` and
`Theseus.Library.Execution`, run from this example directory

```sh
bash verify-auto.sh /absolute/path/to/theseus
```

[verify-auto.sh](verify-auto.sh) checks [the source hashes](inference.sha256),
builds the modules once, checks the same object hashes around each consumer
and compares three translations using the native importer. Lean tracing in
`Automatic.log`, `OtherLoops.log` and `ThreePaths.log` shows the layouts,
invariants and proof scripts. [Command hashes](commands.sha256) and
[output hashes](emitted.sha256) bind all six examples. The logs are under the printed output directory.
[FlowControls.lean](FlowControls.lean) tests analysis separately.
[AuditInference.lean](AuditInference.lean) checks six root types, loop
and objective use, required dependencies and axiom closures before the
manual proofs are built. [Parity.lean](Parity.lean) then checks both
original contracts, two framed calls and two empty calls. Its dependency
checks exclude the earlier solutions. The script checks twenty-one named
kernel acknowledgements for `LoopSyntax`, twelve scalar inference modules
and eight example and audit modules. The six base modules and `Program` are inputs
to those checks.

[controls.sh](controls.sh) checks seven failures and saves full Lean goals
under `edits/<case>/diagnostic.txt`. Changing the predicate or dropping
ordering fails a prefix or partition obligation. Counting misses instead
of hits, discarding the midpoint, stalling the cursor and reading one past
the current position fail respectively at prefix update, invariant
preservation, strict decrease and the array bound. Each C++ edit must
translate before its proof can fail.
