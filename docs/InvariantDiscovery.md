# What information does a loop proof need?

A developer asks an agent to prove that a C++ loop counts occurrences of a
key. The agent knows the bounds, the values of every local, the next item
and even the correct final count. Is it worth trying another formula over
those values?

**Theseus can prove that every such formula fails.** It can give the agent
two inputs and one set of locals for which any valid invariant has to give
opposite answers. The result is available while the correctness proof is
open. The same inputs help find a formula that works.

## Try it

Build the [SDK](../README.md#build-the-sdk), then run these commands from
the checkout. The output directories must be new.

```bash
work=$(mktemp -d)
demo=examples/terminal/search/discovery/run.py
python3 -B "$demo" --target count --out "$work/count"
python3 -B "$demo" --target binary --out "$work/binary"
python3 -B "$demo" --target ends --out "$work/ends"
```

Add `--open` to any run to stop after the diagnosis and the first proof
suggestion. To inspect a completed run, open `open.lean`, `open.json`,
`diagnosis/replay.log`, `session.jsonl` and `replay.json` in that order.
The two-ended example also writes `automatic.json`.

### One pair can rule out a whole approach

In [count_equal](../examples/terminal/search/search.cpp), `i` is the next
index to read. An invariant is a yes/no test on the input and the locals.
It must accept the initial state, keep accepting after every iteration
from a state it accepts, and allow only correct returns at exit.

| Input, key 7 | Locals | Next item | Final count required | What any valid invariant must do |
| --- | --- | --- | --- | --- |
| `[7,4,4,7]` | `i=1, count=1` | 4 | 2 | Accept. The first read reaches these locals. |
| `[4,4,7,7]` | `i=1, count=1` | 4 | 2 | Reject. Continuing from these locals counts two more hits and returns 3. |

The second row is hypothetical. The real loop would have `count=0`
there. It matters because preservation and exit apply to **every** state
an invariant accepts. An agent cannot fix this by rearranging arithmetic
on the six visible values. It needs information about the contents on one
side of the cut.

[The Lean example](../examples/terminal/search/discovery/Proof.lean)
supplies just two ordinary inputs. `crossRuns` follows each input, reuses
the locals at each cut with both inputs and follows the continuations.
`cpp_check_view` produces `lost.pair`. Its premise is `Valid scan j`
for an arbitrary proposed invariant `j`. No proof of `App.result` and no
assumption that the program is correct appear in this argument.

The next experiment gives the learner two counters and the function for
counting matches on an array. It tries applying the function to the
whole array and to both sides of each counter. It first rejects the bounds
alone at an exit. Then `count = i` fails when the next item is a miss.
It returns `count = matches(take i)`. Lean still needs to check this
proposal for arbitrary allowed inputs.

### Two different reasons to change a proof

Give the learner just `count`, `total` and the number of hits in the
unread suffix. An arbitrary formula can work. A conjunction of equality
and order tests on these three numbers cannot. Theseus records which
tests entry and preservation force it to discard. It checks that **even
all the remaining tests together** admit a bad exit. Adding more
comparisons from the same list can never help.

With `with_sums` the learner changes its language only after this proof.
It finds `total = count + unread`. Lean proves this candidate and the
prefix candidate agree. The [binary search example](../examples/terminal/search/discovery/binary/Proof.lean)
has a different result. The original comparisons suffice. It learns
`lo ≤ answer ∧ answer ≤ hi`. Two checked pairs explain why seeing the
locals and just one of those Booleans is insufficient. This leaves open
other ways to encode the same information.

| Evidence in the open project | What an agent can do next |
| --- | --- |
| `model_conflict` | Review the modeled transition and specification. There is a path from entry to a bad exit with no switch of input or state. |
| `insufficient_view` | Choose new observations separating a reported pair. On a path with several transfers, at least one transfer must be distinguished. |
| `no_candidate` | Change the comparison language or the required base predicate. An impossibility theorem covers arbitrary-length conjunctions in the chosen language. |
| `candidate` | Use the generated definition, `.safe` and `.spec`. Prove `Valid` by entry, preservation and exit. |
| `not_refuted`, `budget` or `no_samples` | There is no certificate of success. Vary the inputs, improve the sample or attempt the universal proof. |

For a marked theorem matching the negation of the current goal,
`theseus suggest` returns its name and the associated counterexample
when available. The lookup checks unification and rejects unsolved premises.
The command examines up to 32 marked theorems and returns up to eight.
The search is incomplete. A matching theorem is advice until its dependencies
have been audited. See the [command and JSON reference](TerminalAPI.md#can-any-invariant-use-only-these-observations).

### From a discovered law to an automatic C++ proof

[The third loop](../examples/terminal/search/discovery/ends/search.cpp)
keeps an unread interval `[lo,hi)`. If the left element matches, it
counts it and increments `lo`. Otherwise it decrements `hi` and counts
the right element if it matches. The same element can be inspected
several times. Each iteration consumes exactly one element.

The experiment takes two independent routes to the same locked contract.

1. **Learn and generalize.** The learner only sees samples from the
   left-on-hit policy. It discovers `total = count + unread` on the
   current window. [The proof](../examples/terminal/search/discovery/ends/Proof.lean)
   establishes `everyPolicy` for *every* deterministic function selecting
   an endpoint from the input and locals. `viaInvariant` supplies the C++
   execution proof for the particular imported implementation.
2. **Prove automatically.** The runner temporarily removes the model and
   replaces the proof with the unchanged [ordinary counting script](../examples/terminal/search/count/Proof.lean).
   When a branch changes the upper endpoint, [scalar inference](../Theseus/Framework/ScalarInfer.lean)
   now proposes the objective on `xs.take lo ++ xs.drop hi`. These are
   exactly the elements consumed so far. The generated proof checks the
   original body, including each access, arithmetic operation and strict
   decrease. It needs no example inputs or hand-written induction problem.

The equation in `learned_iff` explains the relationship between the two
routes. The automatic rule was implemented explicitly after observing
the conservation law. The learner does not modify the framework. The
ordinary prefix script failed on the two right-end branches before this
rule was added. The original one-ended count and binary search already
had automatic proofs.

## What Lean establishes about information

### When no predicate can work

[View.lean](../Theseus/Interface/View.lean) allows a path to switch
representatives whenever the observations agree. On every ordinary step,
validity propagates acceptance. On every switch, dependence on only the
observations propagates acceptance. Reaching an incorrect exit is therefore
a contradiction.

`visible_iff` proves both directions. A valid predicate depending only
on a view exists exactly when there is no such finite path. For the
converse, take the predicate of observation values from which no bad
path starts. This direction uses classical reasoning over **all paths**.
The executable search on finitely many rows can only certify a found
obstruction. It prioritizes concrete steps over switches. The theorem
does not depend on path optimality.

### What a summary has to remember

[Cursor.lean](../Theseus/Interface/Cursor.lean) covers scans whose index
advances by one to a known length. Assume equal-index updates are injective
on allowed inputs and there is at most one successful terminal head.
For every in-range index, a valid invariant must accept the actual head.
If it accepted a second head, both would lead to the same successful exit.
Cancelling the steps backwards makes the two heads equal.

By `uses_iff`, given any valid invariant, a summary of the input and
index is enough, alongside the locals, exactly when equal summaries
determine the same canonical head at every shared legal cut.
`adequate_iff` separates this requirement from the obligation that the
canonical execution actually finishes with a correct result. These
hypotheses matter. For example, a loop can erase an irrelevant temporary
and lose injectivity.

[Summary.lean](../examples/terminal/search/discovery/Summary.lean)
instantiates this result for counting. Encode `m` bits as a first half of
hits and misses and append their complements. All arrays have length
`2m`, key 7 and `m` hits, with `2m ≤ INT_MAX`. Give these metadata
to the invariant for free.

* **One summary fixed at entry** must have at least `2^m` distinct values
  on this family. Knowing all prefix counts recovers each bit by taking
  differences. `static_capacity` proves injectivity.
* **A summary recomputed at the cut** needs at least `m+1` values at the
  midpoint. Every first-half count from 0 to `m` occurs. The prefix
  count attains the bound on this family. See `adaptive_capacity`,
  `adaptive_range` and `adaptive_suffices`.

These count logical distinctions. They do not measure C++ memory. The
summary may see the index, but cannot inspect the accumulator it will be
used to check. Otherwise a one-bit equality test could encode the answer.

### How many cells would an invariant have to inspect?

[Queries.lean](../Theseus/Interface/Queries.lean) asks a different question.
A decision tree chooses measurements adaptively, with each choice allowed
to depend on all preceding answers. Its free inputs are specified by a
view. For each rival input with the same free observations that must be
rejected, record the indices of the measurements on which it differs.
The transcript on the original input has to hit each set. Otherwise the
rival would follow the identical branches and obtain the same decision.

For the input `[7,7,7,4,4,4]` at `i=3, count=3`, give the locals, key and
total for free. Each paid query asks if one of the six positions matches.
Swap any first-half item with any second-half item. The nine alternatives
force the transcript to hit all nine pairs. Missing one position in
each half would leave their pair unexamined. **At least three reads**
are necessary on this input, even adaptively. `cpp_query_bound` certifies
this before the successful strategy is defined.

The two discovered formulas give a matching strategy. Read the prefix
when it is shorter. Otherwise count the suffix and test the conservation
law. `cheaper_valid` proves validity for every fixed length and
`cheaper_spec` bounds reads by `min(i,n-i)`. `tight` proves equality at
the six-element witness. The automatic lower bound is local to the chosen
input, fields and cut. A list hitting every observed pair alone does
not prove a strategy works elsewhere.

**The worst-case cost is exactly `min(i,n-i)` at every legal cut.**
The [symbolic argument](../examples/terminal/search/discovery/Proof.lean)
generalizes the six-element experiment. Put `i` hits before the cut and
`n-i` misses after it. Even with free access to the total, any valid
decision tree must inspect every flag on at least one side. If it skips
one on each side, swap those two items. The same sequence of answers
would make it accept the same locals on the modified input, where the
prefix count is one smaller. This contradicts the forced-head property.
`wholeSide` proves this disjunction for all adaptive plans and `lowerBound`
deduces the read count. Together with `cheaper_valid` and `cheaper_spec`,
`optimal` shows that the two learned formulas suffice to attain the bound.
This is a worst-case statement for the match-flag interface. It includes
empty arrays and both end cuts. A different paid operation, such as
querying a prefix sum in one step, changes the question.

## Experiments

After completing the three commands above, keep the same shell and run

```bash
python3 -B tests/interface/benchmark.py "$work/count" "$work/binary" "$work/ends"
python3 -B tests/interface/ends.py
python3 -B tests/interface/replay.py
```

[The benchmark](../tests/interface/Bench.lean.in) imports the isolated
diagnosis modules. They contain the problem definitions and search
commands but no universal validity proofs. The script compares against
literal enumeration and exits with an error if the costs disagree on
these cases.

### What happens without hypothetical states?

For each loop, hold the two input seeds, vocabulary and learner fixed.
First supply just the heads encountered in the ordinary executions.
Then include hypothetical continuations. Count how many of the expanded
sample rows violate entry, preservation or exit for each proposal.

| Loop | Ordinary heads | Expanded heads | Tests added using only ordinary heads | Failing rows on expanded sample | Tests added after expansion | Failing rows after expansion |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | 10 | 18 | 0 | 2 | 1 | 0 |
| Binary search | 6 | 10 | 0 | 2 | 2 | 0 |
| Two-ended count | 10 | 22 | 0 | 2 | 1 | 0 |

On correct runs, a base predicate true at every visited head can look
perfect. Its failure is admitting other heads. The expanded sample reveals
that mistake. Zero failures is a fit to the training rows. Separate
universal proofs close all three contracts. There is no agent success-rate
claim here.

### How expensive is search?

The learner starts with the required bounds. It adds the first
counterexample and rebuilds a table of Boolean columns. Each column
encodes one test on the current and successor states. A fixed point
eliminates impossible tests. Breadth-first search branches on tests that
can exclude a failing antecedent. It merges equal truth signatures
within the current table. New rows may separate previously identical
columns, so it rebuilds from the original vocabulary. The sixth failure
forces a full table. Returned proposals are directly rechecked on all
supplied rows.

Observed medians in microseconds on arm64 macOS with Lean 4.37.1,
one Lean thread, one warm-up batch, then nine batches of five calls
in alternating order. Each row measures a single language, excluding
probe generation, project startup, rendering, certificate construction
and kernel replay. `Full` includes building the table, pruning and
search. `On demand` includes counterexample collection and the learner's
sample checks. `Direct` enumerates zero, one and two tests and stops at
the first fit. It cannot prove arbitrary-length impossibility.

| Case | Rows | Comparisons | Final table rows | Direct μs | Full μs | On demand μs | Full table branches before → after pruning |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Prefix | 18 | 63 | 2 | 307 | 1,300 | 447 | 49 → 5 |
| Suffix, comparisons only | 18 | 9 | 3 | 397 | 271 | 192 | 5 → 0 |
| Suffix, sums | 18 | 45 | 3 | 466 | 982 | 608 | 21 → 5 |
| Count grid | 240 | 63 | 4 | 1,601 | 19,456 | 2,118 | 42 → 2 |
| Binary search | 10 | 18 | 4 | 675 | 227 | 438 | 8 → 3 |
| Binary search grid | 900 | 18 | 3 | 20,559 | 22,544 | 5,627 | 4 → 2 |
| Two-ended count, sums | 22 | 45 | 4 | 513 | 1,199 | 946 | 13 → 3 |

The count grid covers all 16 arrays of length four over two values and
all 15 bounded pairs of counters. The binary grid covers all 15 sorted
arrays of length four over three values, all 15 windows and four
possible previous midpoints. Both grids are deterministic.

The binary grid benefits from avoiding most of the table and repeated
literal evaluation. Direct enumeration wins on the one-test count grid.
On ten binary rows, just building the whole table wins. Wall-clock time
for a full replay is dominated by other work. In the same local tests,
`kernel_ms` alone ranged from 3,654 to 6,551 across the four final
replays. These timings illustrate tradeoffs on small problems. They
are sensitive to the machine and load.

### Checks against misleading results

* [View tests](../tests/interface/View.lean) compare search with direct
  truth tables on 10,125 three-head problems and views. A separate case
  needs two switches. An ordinary bad run takes priority over a shorter
  path with a switch.
* [Learning tests](../tests/interface/Learn.lean) compare enumeration,
  unpruned, pruned and on-demand search on 375 small problems. They
  include duplicate labels, an empty vocabulary, rejected entry, empty
  samples and an exhausted budget. A generated `.spec` uses the typed
  measurement definitions even if their display labels lie.
* [Query tests](../tests/interface/Queries.lean) compare hitting-set
  search and the lower-bound checker against all eight read sets for
  each of 128 families on three measurements. [Refutation tests](../tests/interface/Refutations.lean)
  check that a theorem with an extra unresolved premise does not
  suppress proof suggestions.
* [C++ controls](../tests/interface/ends.py) replay a less-than predicate
  and a policy that consumes misses on the left. Flipping the right
  comparison, stalling the left endpoint or indexing past the end
  must fail at the expected obligation. A failed automatic proof alone
  does not certify a C++ bug.

## Related work and the research question

**Can a verifier teach an agent which information a proof must use,
before either one has a proof of correctness?** The useful outcome is
an independently checkable reason to stop trying a family of proofs
and an explicit obligation for the next family.

| Research direction | What it contributes to this experiment |
| --- | --- |
| [ICE, CAV 2014](https://madhu.cs.illinois.edu/CAV14ice.pdf), [decision-tree ICE, POPL 2016](https://madhu.cs.illinois.edu/popl16.pdf) and [Horn-ICE, OOPSLA 2018](https://arxiv.org/abs/1712.09418) | Preservation failures are implications. A bad step alone permits accepting its successor or excluding its predecessor. A bad continuation can remove the first option. The implemented learner handles deterministic single-step implications. |
| [Houdini](https://fastpl.doc.ic.ac.uk/SoftwareReliability/2016-2017/papers/Houdini.pdf) and [ExplainHoudini](https://www.microsoft.com/en-us/research/publication/explainhoudini-making-houdini-inference-transparent/) | Start with a strong conjunction, remove incompatible tests and explain the removals. Here a small sequential trace justifies impossibility even when the fast implementation removes many tests together. |
| [Postcondition mutation](https://arxiv.org/abs/1407.5286) and [LoopInvGen](https://arxiv.org/abs/1707.02029) | Reuse the specification and expand the feature set. Here the learner applies an existing objective at candidate cuts. Switching from comparisons to sums requires explicit negative evidence. |
| [Predicate Abstraction with Minimum Predicates](https://www.sei.cmu.edu/library/predicate-abstraction-with-minimum-predicates/), [Abstract Interpretation Repair](https://www.math.unipd.it/~ranzato/papers/pldi22.pdf) and [Controllers with Minimal Observation Power](https://arxiv.org/abs/1207.1276) | Choosing observations and refining insufficient abstractions are established problems. The path proof here gives the proof author concrete pairs that any repair must separate, with no syntactic restriction on the predicate over the chosen view. |
| [Proving Unrealizability for Syntax-Guided Synthesis](https://arxiv.org/abs/1905.05800), [Unrealizability Logic](https://arxiv.org/abs/2211.07117) and [its automation](https://cseweb.ucsd.edu/~jik083/papers/oopsla24_ul.pdf) | Finite examples and proofs about whole families can establish that a synthesis problem has no solution. The Theseus certificates target a particular induction problem and distinguish missing observations from missing operations. |
| [Decision-tree complexity](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf), [streaming lower bounds](https://www.cs.columbia.edu/~josh/cs-theory/2024/notes/Streaming_Algorithms_P2.pdf) and [Complexity and Information in Invariant Inference](https://arxiv.org/abs/1910.12256) | Indistinguishable inputs give lower bounds. Separate the number of distinct summary values, the number of observations needed to evaluate a predicate, and the number of verifier queries needed to discover it. This work proves bounds on the first two. |
| [Feedback on local reasoning errors](https://arxiv.org/abs/2605.17914) and [learning with an incomplete inductive teacher](https://arxiv.org/abs/2602.21073), both preprints | Useful feedback can be more precise than a failed verification condition. Here an agent can consume a Lean theorem and a concrete pair even when several different repairs are possible. |

The research hypothesis worth testing is the combination of **checked
obstructions, quantitative requirements for a repair and reuse in a
proof on the original C++**. The mathematical ingredients above have
substantial precedents. These examples do not establish academic
priority. A useful comparison would hold the model, time limit, agent,
tool budget and task split fixed and vary only feedback. Compare failed
goals alone, single counterexamples, checked pairs, and pairs plus
language obstructions. Measure held-out replay rate, repeated attempts
in ruled-out languages, verifier time and regressions after changing the
traversal policy. Keep incorrect programs in the evaluation so success
cannot come from always suggesting a stronger invariant.

## Boundary of the result

The discovery problems are explicit, deterministic [Lean models](../Theseus/Interface/Induction.lean)
with Boolean predicates. The author supplies the cut, allowed inputs,
bounds and measurements. `viaInvariant` proves a sufficient connection
to the selected C++ definition. A negative theorem is about that
induction problem. Another cut, proof rule or specification may avoid
it entirely. Generalization still requires a proof. The search algorithms,
timings and JSON labels carry no proof authority.

[The runner](../examples/terminal/search/discovery/run.py) checks the
negative evidence with `leanchecker` before the solution is present.
It then checks a proposed next step in an unsaved session, loads the
worked proof and runs a fresh replay against the same lock. These
examples use the **library** contract profile. The separate
[trust audit](Trust.md) explains the stricter standalone model boundary.
The C++ semantics, translation assumptions and reviewed specification
remain relevant to interpreting any result.
