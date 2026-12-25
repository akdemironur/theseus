# Contract-only loop discovery

`cpp_discover` takes an imported function, domain, write permission and
result. No user invariant, rank, lemma, slot table, proof or hint is
accepted by the command. The [explicit interface](../mutable/README.md)
remains available. The [read-only interface](../scalar-auto/README.md)
uses separate inference rules and preserves all caller blocks at any length.
[Scalar replay](strong/README.md) now uses this general discovery engine
to prove the same scalar judgment on nine applications, including a loop
with a lexicographic rank. [Mutable region inference](regions/README.md)
adds single-cell propagation, list equations and returned prefix relations
for the six explicit examples and a backward partition.

[Inspect a new contract](inspect.md) to see which affine implications
remain open on entry, during iteration or on exit. [Explain a dropped
row](explain.md) with a Lean-checked vector for the selected branch.
This query also works when no provider theorem exists. A
[concrete refutation](concrete.md) checks a real machine path and
can disprove a call contract on a supplied input.
[Exact return witnesses](witness/README.md) keep both bounds and an
input-dependent equation about the same result, including after writes.

For example, one development program [reloads a counter](development.cpp)
on a branch that reduces another counter. The comparison `i > 0` says
nothing about `j`. The caller gives this entire command.

```lean
cpp_discover program "_Z9countdownPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num 0)
```

The [inferred state](Exploration.lean) preserves the input and bounds
each counter by the array length. Running down `j` leaves `i` unchanged.
Reloading `j` decreases `i`. The selected measure is the pair `(i,j)`
with lexicographic order. The guard and the measure are distinct.
[The loop rule](../../../Theseus/Framework/DiscoverLoop.lean) is
well-founded induction over the actual indexed execution. On each
continuing path it requires the full successor, frame, slot count,
invariant and strict descent. On exit it must establish the postcondition
through the actual C++ return or fallthrough.

## How it works

1. The [entry command](../../../Theseus/Framework/Discover.lean)
   selects the original definition. [Symbolic execution](../../../Theseus/Framework/MutableFlow.lean)
   substitutes each update into the following expressions. It numbers writes
   and keeps all branch alternatives. [Contract projection](../../../Theseus/Framework/DiscoverQuery.lean)
   reads the linear part of the precondition and result. The entire statement
   remains mandatory, including unrecognized conjuncts.
2. [The coordinate space](../../../Theseus/Framework/DiscoverSpace.lean)
   contains length, the optional scalar, locals and an optional immutable
   observation. Try signed linear forms in support and position order.
   Include small integer multiples, signed sums and offsets from source
   constants. Test larger signed subset sums for conservation on the
   simultaneous update. Split disequalities. [Quotient columns](../../../Theseus/Framework/DiscoverDivision.lean)
   constrain the remainder for positive constant divisors. Final
   [operator proofs](../../../Theseus/Framework/DiscoverOps.lean) check
   the numerator, divisor, each signed intermediate and each subscript.
3. [Inductive refinement](../../../Theseus/Framework/DiscoverSearch.lean)
   keeps entry candidates supported by the abstract input constraints.
   Test every remaining inequality on all possible path images. After
   dropping a row repeat with the weaker hypotheses. Remove redundancies
   by implication. When exit fails, mix the missing result inequality with
   signed multiples of exit bounds and test the new candidates again.
   For `expand` this yields `t = 3*i`, absent from the original small
   two-variable directions. Try positive-part affine measures first, then
   pairs whose first component never increases and whose second strictly
   decreases wherever the first may stay fixed.
4. [Integer elimination](../../../Theseus/Framework/DiscoverFM.lean)
   uses gcd rounding, ordered deduplication and minimum projected row
   counts. It guides search only. An unsuccessful implication is unknown.
   Even branches classified as contradictory still need operational proofs.
   An incorrect heuristic could miss a solution. It cannot manufacture a
   theorem through a solver verdict.
5. [Pointwise projection](../../../Theseus/Framework/DiscoverPost.lean)
   and [region inference](../../../Theseus/Framework/DiscoverRegion.lean)
   seek moving intervals covering the data on entry and empty on exit.
   Keep input contents inside, require the projected result outside.
   [Observation lifting](../../../Theseus/Framework/DiscoverObserve.lean)
   tries the original postcondition on an initial or final segment.
   It also isolates a [scalar equation](regions/README.md#mixed-postconditions)
   when another clause need only hold on the final array.
   [Ordered observations](../../../Theseus/Framework/DiscoverCut.lean)
   add `findIdx` as a scalar dimension. Its correspondence with each read
   comparison needs a checked rising predicate and order proof.
   [Binding the predicate](cuts/README.md) distinguishes two queries on
   the same array and supports a threshold computed from several arguments.
   `Space.candidates` combines these proposals and records which facts use
   the whole postcondition. It can run without importing the script renderer
   or any execution rules.
6. [Proof construction](../../../Theseus/Framework/DiscoverRender.lean)
   emits positional annotations and branch successors. Only fixed syntax,
   coordinates and numbers enter the generated script. Each trial checks
   initialization, guard, operations, preservation, rank and exit against
   the imported body. Failed alternatives are discarded and their first
   diagnostic retained in the search trace. No proposal object is needed
   to check the resulting application theorem. The [execution rules](../../../Theseus/Framework/DiscoverOps.lean)
   include the lemmas for ordered reads and shifted slices. The provider
   audit rejects dependencies on the entire projection and candidate code.

The source fragment uses one allocated integer range, one length and up
to one other integer formal, one to five initialized integer locals, one
pre-test loop, pure operations, comparisons, nested conditionals and
a final integer return or void fallthrough. No escaping locals, early
return, allocation, exceptions, nested loops or arbitrary calls.
The entry requires an unambiguous length with two scalar formals.
These judgments require a live range even at zero length, sufficient
block room and memory-preserving evaluation of each argument.
The optional [empty call extension](empty.md) allows null at zero on
all 34 public cases and keeps the original allocation proof.
The syntax, argument-order and frame limits of [the mutable call rule](../../../Theseus/Framework/MutableCall.lean)
apply. Natural coordinates can fail when a signed update becomes
negative. A signed index requires a nonnegativity proof.

The first implementation caps syntax traversal at 128 and paths at 256,
arithmetic alternatives at 64 per path and 128 total, constants at 12,
initial trials at 4,096, extra rows at 64 and final proposals at four.
Elimination bounds width, live rows and generated pairs at 512 per
implication and guards coefficient magnitude during projection. Rows
are provisional. Descent tries at most the initial form count and its
square for pairs. A proof script has a six-million-heartbeat budget.
Timeouts and unsupported forms give no credit. The procedure is incomplete.

## Observations from the first frozen version

The 13 public development cases comprise [six loops](Exploration.lean),
[three strengthened or quantified goals](Strength.lean),
[two coordinate cases](Signed.lean), [counting](Observe.lean) and
[the ordered cut](Cut.lean). All 13 passed. The last two use the original
[normal C++ signatures](../scalar/search.cpp). In this mode each takes four
lines of input. The inferred rows for the cut include `lo ≤ answer` and
`answer ≤ hi`. The count uses the result predicate on a prefix. The
older three-line read-only proofs are excluded from these totals.

An independent author fixed [ten declarations](first/intent.json)
and [one translation unit](first/transfer.cpp) before engine development
finished. The author inventory was sealed at 17:23:11 UTC on 2026-12-21,
SHA-256 `36532d4ff9708fd2afcf4b17869b451b157b2ea8c9b88c4d3373baf80556611a`.
The source list at `594247d:tests/framework/discovery/frozen.sha256` and corresponding compiled objects,
driver, policy and incoming digest were locked before opening the cases,
at 17:48:11 UTC. One attempted proof per case used an unchanged command
with import, namespace and open declarations only. Internal search could
try up to four candidates within the same attempt. New development
transfer has no credit toward separate project reservations.

| Input | First outcome | First version evidence |
|---|---|---|
| [Pair capacity](first/Positive1.txt) | Open | Could not derive the exact quotient after steps of two |
| [Row numbering](first/Positive2.txt) | Proved | Reverse traversal, one store and the upper endpoint as rank |
| [First differing value](first/Positive3.txt) | Open | Returned index lacks the quantified stopping fact |
| [Reflection](first/Positive4.txt) | Proved | Inward motion, asymmetric copy, protected first half and center |
| [Deferred replacement](first/Positive5.txt) | Open | Found a lexicographic rank but lost the reason for a pending store |
| [Vote margin](first/Positive6.txt) | Open | The signed difference does not close on the processed prefix |
| [Classification](first/Positive7.txt) | Proved | Two write branches and the original-cell comparison |
| [Stall](first/Negative1.txt) | Rejected | No strict measure on the stationary edge |
| [Missed negative](first/Negative2.txt) | Rejected | The untouched branch cannot establish zero |
| [One past end](first/Negative3.txt) | Rejected | Unproved bound for the incremented index |

The first denominator is **3 of 7 valid**, with **3 of 3 invalid rejected**.
There was no repair between cases. A proof failure alone is inconclusive
about semantic validity. See the independent input descriptions for
the negative witnesses. No unsafe variant needs to run.

## Checking and cost

From the repository root with the base modules and CLI available,
`bash tests/framework/discovery/verify.sh` checks the pins, imported
syntax, development applications, transfer outcomes and named module
replays. Use the reported output directory as the argument to
`python3 -IB verification/deterministic/scalar-cost/discovery.py`.
[Trace accounting](../../../verification/deterministic/scalar-cost/discovery.py)
records the program key, rows, candidates, rank, time and emitted text.
The search trace includes the rejected inequalities, path numbers and
diagnostics for failed alternatives. The final cost excludes proof terms
produced internally by the elaborator. Counts use physical lines and
the repository's lexical token metric.

| First version | Lines | Tokens |
|---|---:|---:|
| Reused shared rules in the pin | 3064 | 39211 |
| Added framework | 1427 | 16222 |
| Development commands | 53 | 683 |
| Complete development application files | 125 | 931 |
| Emitted development scripts | 706 | 8690 |
| All ten independent input commands | 44 | 591 |
| Emitted scripts for three successes | 152 | 1937 |

No application-specific handwritten proofs, hints or helper lemmas.
[Review code](DiscoveryAudit.lean) checks the statement, actual use of
operational rules and dependencies separately from the generator.
[Development review](AuditDiscovery.lean) includes eight false expectations.
[Transfer review](first/AuditTransfer.lean) checks every successful case.
The first independent kernel replay covered all 29 named modules. These are
focused checks. Importer and reviewer code and C++ text are outside the
command and script columns.

## Second frozen version

After making the first inputs public, revision two proved all seven
original valid commands. These are development results. The first
observations above belong to revision `594247d`. Use that revision for
its pins, diagnostic expectations and source costs.

* [Affine elimination](../../../Theseus/Framework/DiscoverSpace.lean)
  concatenates every path's symbolic change, including coefficients
  and offsets. Integer pivot elimination carries the combination of
  coordinates along. A zero row gives a linear combination that can
  be compared against its initial value. This yields both
  `spare + 2 * slots = n` and `t = 3 * i`. A missing image excludes
  its coordinate. [Eight substitution checks](Conserved.lean) include
  dependent updates, two pivots and contradictory paths. After gcd
  normalization, discard candidates exceeding 4,096 in absolute weight
  or 2,147,483,648 in absolute bias.
* [Path implications](../../../Theseus/Framework/DiscoverPaths.lean)
  start from comparisons and take their preimages along every edge.
  They propose persistence of an initial equation or a stable read
  comparison on that part of the state space. Consider the first 16
  markers and the first 16 observations. Keep up to 16 implications.
  This yields `pending > 0 → data[pos] = key` and the independent
  measure `(n - pos, 1 - pending)` for the deferred write.
* [Result projections](../../../Theseus/Framework/DiscoverPost.lean)
  match the actual return equation under a natural existential. Lift
  each pointwise conjunct to a covered region or to the entire array
  when stopped. The caller must still get the full existential. For
  the differing value search the additional inequality `pos < end`
  implies `end = n`. The signed vote difference uses the same observation
  mechanism with two more length rules for appended lists and singletons.

A second author inventory (SHA-256
`818e8b665bc5376961ebe4d8365d428457fc64b88fdc516526eac46079101bd3`)
was sealed at 17:52:19 UTC. At 18:03:55 UTC on the same day the revised
engine was locked with 30 sources and their compiled objects before
opening this inventory. The [C++](second/transfer.cpp), [intent](second/intent.json)
and all eleven input declarations are unchanged. The wrapper uses a
different module name so providers and the two equal program names
are checked in separate import graphs.

| Second input | First outcome with revision two | Evidence |
|---|---|---|
| [Fill](second/Positive1.txt) | Proved | Non-equality guard, nonstandard parameter order, one store |
| [One sample delay](second/Positive2.txt) | Open | The retained first cell prevents emptying the proposed interval |
| [Round up](second/Positive3.txt) | Open | Missing congruence for signed safety and the quotient |
| [Count below](second/Positive4.txt) | Proved | Infers `n + smaller = pos + free_end`, uses `n - pos` and a prefix count |
| [Rotate](second/Positive5.txt) | Open | Missing saved value on the delayed store |
| [Rectify](second/Positive6.txt) | Open | Pointwise maximum |
| [Uniform](second/Positive7.txt) | Open | Boolean universal test over a suffix |
| [Adjacent pairs](second/Positive8.txt) | Open | Guard arithmetic and final relation between neighboring cells |
| [Stalled write](second/Negative1.txt) | Rejected | No strict decrease on the unchanged path |
| [Forward overwrite](second/Negative2.txt) | Open | Interval search stops before testing the requested content |
| [Invalid read](second/Negative3.txt) | Rejected | Need `remaining < length` for the first read |

Second denominator **2 of 8 valid**, **2 of 3 invalid rejected for the
intended reason**. No invalid declaration got a proof. The independent
[overwrite witness](second/witness.cpp) on `[1,2,3]` produced `[1,1,1]`
with GCC and Clang at `-O2`. The contract requires `[1,1,2]`. The witness
does not earn proof-search credit. [The second audit](second/AuditSecond.lean)
checks both successes. Named replay covered 35 modules in the main
group and four in the separate second group.

| Second version | Lines | Tokens |
|---|---:|---:|
| Added framework including revision one | 1634 | 18617 |
| First set, emitted scripts for seven successes | 394 | 4950 |
| Second set, all input commands | 46 | 625 |
| Second set, emitted scripts for two successes | 107 | 1433 |

Reused support, the development panel counts and first input command
costs stayed the same. Both sets use zero application-specific proof
lines. Independent auditors and regression checks are separate.

## Third frozen version

After exposure the eight valid second declarations passed, and all
three invalid cases failed at the intended obligations. This includes
a content obligation after the forward overwrite. Revision `404773d`
records the unchanged second trial.

[Congruences](../../../Theseus/Framework/DiscoverResidue.lean) use
the gcd of the changes in every branch of an affine coordinate.
For `room` this gives `room % 3 = 0`. It suffices for both signed
safety and exact rounding. Unknown images and a trivial gcd contribute
no conjecture. See [synthetic checks](ResidueChecks.lean).

[Captured cells](CaptureChecks.lean) use a stable index, a version-zero
read and preimages that either assign or preserve the coordinate. Replay
must prove that the selected cell still has its input value. The region
filter now allows uncovered ends bounded by offsets up to four from
the source constants. The frame and postcondition must still hold at
every index. Pointwise projections can refer to other current cells.
The stepped comparison and exchange proof uses these rules with the
parity of the cursor. Other additions cover integer minima and maxima,
casts in updated indices, and Boolean observations on lists.

An independent [third inventory](third/intent.json) of [new programs](third/transfer.cpp)
was sealed at 18:10:17 UTC on 2026-12-21 with SHA-256
`27f8097b1227ead618682c78baaf668737f7cc42127ff9b7872f39712d069d25`.
The third source and object lock at 18:13:32 UTC covered 31 shared
modules. The first attempt on all nine used the same limits and
original commands. [The reviewer](third/AuditThird.lean) type checks
the exact contracts of the three successes.

| Third input | First outcome with revision three | Evidence |
|---|---|---|
| [Distance from end](third/Positive1.txt) | Proved | `remaining + distance = n`, a decreasing endpoint and a backward write |
| [Time since marker](third/Positive2.txt) | Open | Needs a reverse search law for the observed prefix |
| [Left channel](third/Positive3.txt) | Proved | Writes even indices only, checks arithmetic for steps of two and leaves all odd indices unchanged |
| [Broadcast](third/Positive4.txt) | Open | Found `n - dest + unread` but lacks the relation between the count and the cells |
| [Running peak](third/Positive5.txt) | Open | Missing relation between the accumulator and the prefix fold |
| [Step mask](third/Positive6.txt) | Proved | Two moving ends and different stores, including thresholds outside the array |
| [Stalled ordering](third/Negative1.txt) | Rejected | No descent for paths moving in opposite directions |
| [Wrong maximum](third/Negative2.txt) | Rejected | Unproved result and bounds. [Actual witness](third/witness.cpp) gives 3 on `[5,3]` with floor 0 |
| [Unchecked increment](third/Negative3.txt) | Rejected | `INT_MAX + 1` is outside signed range |

Third denominator **3 of 6 valid**, **3 of 3 invalid rejected for the
intended reason**. The first observations across the three versions
were 3/7, 2/8 and 3/6. Pooling them would mix different engines.
All inputs are now public. These cases do not measure the original
reserved cohorts.

| Third version | Lines | Tokens |
|---|---:|---:|
| Added framework since before version one | 1694 | 19341 |
| Emitted for 13 development cases | 728 | 9166 |
| Emitted for seven first cases | 407 | 5251 |
| Emitted for eight second cases | 476 | 6086 |
| All nine third commands | 38 | 516 |
| Emitted for three third cases | 159 | 2194 |

Reused support and all earlier command costs are unchanged. The third
version has 31 proof successes with zero application proof lines.
The named module check covers 38, ten and five modules in three groups.

## Public regression results

Version four (`137bfaa`) adds three operations after publishing the third
set at `0ead426`. Every one of these cases is now a regression case.

* [Scalar projection](../../../Theseus/Framework/DiscoverPost.lean)
  opens a numeric return equation over input and key. Discard a term
  that captures another binder. Try the equation on slices of the
  original input while retaining the separate mutable region claims.
  For the frequency broadcast this infers
  `total = (xs.drop unread).count selected` and uses
  `n - dest + unread` as the measure. It decreases in the reading stage
  and in the writing stage.
* [Boundary projection](../../../Theseus/Framework/DiscoverObserve.lean)
  takes a pointwise equation `x = F(input, key, j+1)` in either direction.
  Replace the successor by a fresh variable and check reapplication.
  Try other locals at possible moving boundaries. This infers
  `peak = (xs.take pos).foldl max 0` for a running aggregate. The proof
  instantiates earlier cell facts at the index under consideration
  before normalizing the old and new slice expressions.
* Slice simplification covers reverse, first index and left folds.
  [Projection controls](Projection.lean) check both equality orientations,
  wrong offsets, leaked binders and unrelated arithmetic. Traversal checks
  application arity before reading an argument. A development build
  produced an internal diagnostic on a partial application while still
  returning status zero. The driver now enables abort on panic and
  rejects such diagnostics.

The three cohorts share the same source and object pins. Each application
imports only the discovery entry and its syntax. The scope reviewer
checks imported providers, target, argument layout, slot count, guard,
live operational rules, strict descent, writes and approved axioms.
It excludes dependencies on the proposal algorithms and peer proofs.
The reviewer's expected values are absent from the discovery path.

| Public inputs at `938bb17` | Valid proofs | Invalid, intended failure | User lines including invalid | Emitted lines for proofs |
|---|---:|---:|---:|---:|
| Development | 13/13 | — | 53 | 728 |
| First | 7/7 | 3/3 | 44 | 407 |
| Second | 8/8 | 3/3 | 46 | 476 |
| Third | 6/6 | 3/3 | 38 | 363 |

The 34 valid commands total **145 lines and 1,981 tokens**. No manual
invariant, measure, application lemma, hint or proof body contributes
to those applications. The emitted scripts total 1,974 lines and
25,299 tokens. The discovery implementation totals 1,793 lines and
20,174 tokens in addition to 3,092 lines and 39,422 tokens of pinned
shared support. These figures exclude the imported translations, C++,
audits and integration scripts. They do not measure time saved.

The first replay candidate closed 33 of 34 valid public commands.
The rounding proof used the second. Two measures are lexicographic.
These statistics are for the published suite after development, with
no further blind credit. Named replay covers 39, ten and eight modules.
For example, inspect `FinalPositive4.log` in the output directory.
The trace shows each proposed inequality, entry/step eliminations,
conservation, exit checks and unsuccessful ranks, the selected measure
and the composition of the scalar and pointwise proposals. Inspect
`FinalNegative2.log` to see the branch trying to replace a running
maximum with a value only known to be above the initial floor.

The [current source list](inference.sha256) includes `LoopSyntax`, shared
by scalar and mutable analysis. Rebuild `ScalarBind` before `RangeCall`.
The earlier per-conjunct projection added 20 lines and 166 tokens to
the discovery modules, then 1,813 lines and 20,340 tokens.
The [additional parameter study](strong/arguments/README.md) includes
the subsequent role and initial-bound extensions. See the
[separate regression](regions/README.md#mixed-postconditions) for its
three commands, rejected candidates and independent audits. The table
above keeps its original cohort and measurement.
The [historical list](frozen.sha256) remains at version four. The
[decoder comparison](../../../verification/deterministic/scalar-cost/total.md)
explains the change in costs and the separate two-store test.

### Three distinct interfaces

| Command | What the user supplies | What is inferred |
|---|---|---|
| `cpp_readonly` | Source and contract | A prefix or interval schema for a restricted read-only fragment |
| `cpp_mutable` | Source, contract, invariant and measure | Layout, local costs, branches, stores, frames and proof obligations |
| `cpp_discover` | Source, contract and write permission | Affine and logical relations, regions, observations, rank candidates and execution proof |

The third path does not invoke the first inference engine. It uses the
same call and indexed execution laws as the mutable path. An explicit
invariant remains useful for unsupported observations, richer control
flow or when a valid proof is outside the finite search.

## Why an affine candidate failed

The optional [diagnostic](../../../Theseus/Framework/DiscoverFailure.lean)
searches a finite box. Its four outcomes distinguish a missing affine
image, a coefficient row wider than its vector, no hit within the budget
and a concrete violating vector. Digits run through 0, 1, −1, 2, −2,
3, −3 with the first coordinate changing fastest. A hit refutes the
projected implication. The projection can omit predicates and does
not prove that any C++ execution reaches the vector.

The [application](FailureChecks.lean) takes the actual initial values,
edge, exit and contract projection of [expand](strength.cpp).
Let `n` be the length, `i` the cursor and `t` the total. The remaining
coordinate is unused. All five trial rows occur in the discovery pool.
The test selects these five to expose two successive rounds of deletion.

| Obligation | Witness in coordinates `(n, unused, i, t)` | Consequence |
|---|---|---|
| Entry requires `i ≥ 1` | (0, 0, 0, 0) | Remove the positivity claim in round one. |
| Preserve `t ≤ 2*i` | (1, 0, 0, 0) | The first update produces `i = 1` and `t = 3`. The first round's false premise hid this case. |
| Exit implies `3*n ≤ t` from `i ≤ n` and `t ≤ 3*i` | (1, 0, 1, 0) | The weaker conjunction is insufficient. The 50-vector search is inconclusive. Vector 51 refutes the implication. |

Only a checked violation removes a row. Every round retests the
survivors under the smaller conjunction. `removed` proves deletion has
a witness. `shrinking` and `stable` establish monotonicity and the
pool-length round bound. `retain` preserves every inductive subset for
arbitrary budgets. A fixed point alone gives no proof of validity.
The application proves initiation and preservation of the final
`i ≤ n` and `t = 3*i` at all integer points, and both directions of
`t = 3*n` on exit. It compares these rows and the measure `n − i`
with the actual discovery proposal.

The [dependency checks](FailureAudit.lean) keep this mathematical
test independent of the [operational contract](Strength.lean).
The latter still proves the full selected call, including signed bounds,
progress, four slots, unchanged array and return. The diagnostic has
no role in accepting any of the 34 provider proofs above.

The phase command runs [malformed and budget controls](FailureControls.lean)
and checks seventeen additional named modules in `diagnostics`. The original
four isolate the mathematics. Six apply the checker to actual
discovery rows, both before and after a successful proof. The last seven
check machine executions and refute contracts using a return value
or a [cell read after the call](concrete.md#checking-a-returned-cell). Their
[source pin](diagnostics.sha256) is separate. Using the same lexical
meter as the provider study, the original optional library adds 184 active lines
and 2,310 tokens. The three hand-written tests and audit add 220 active
lines and 3,153 tokens. These costs cover the explanation of the failures.
They exclude the earlier automated proofs.

The [journal](../../../Theseus/Framework/DiscoverSearch.lean) adds 27
active lines and 362 tokens to the common engine. The [explanation](explain.md)
and [input inspection](inspect.md) modules together add 140 active lines
and 1,827 tokens outside ordinary discovery. Their four checks and audits
add 193 active lines and 2,170 tokens. The row certificate records the domain
and inequalities. It gives no reachability judgment.

[Concrete diagnostics](concrete.md) add 339 active lines and 4,795 tokens
across three shared modules and 160 active lines and 1,813 tokens in four
check files. These proofs establish individual executions from legal
call states. They do not require a proof of the corresponding loop.
