# Deductive verification comparison protocol · round 1

## Starting point

The baseline is Git commit `8772193d19f1f150ca49e62bc7a63001c370762a`,
tree `7716ae9739a6b70f55f986ab6747018e0e2a593e`. This fixes the bytes of
the C++ files, selections, translations, Lean definitions and theorem types,
control programs, generators, primitive models and their configuration. Use
`git archive` of this commit for the original arm. Check the [library
reproduction](LibraryReproduction.md) on the original inputs before attributing
a change to the framework. Keep historical and repeated observations separate.
Never refresh a frozen file in place to accommodate a new measurement. Record
any correction as a new round with its reason and rerun both sides.

The launch machine runs Linux x86-64 (LP64), i9-10850K, 10 cores/20 threads,
32,180,568,064 bytes RAM, 8 GiB swap, 8 MiB stack. The model has signed
32-bit integers and an append-only store with a limit of 2^31 slots. Per-call
slot bounds, representability, alias and ownership conditions, premises about
successful allocation and the concurrent primitive contracts belong to the
theorem, independently of process limits. The toolchain at launch is

* Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`), Iris-Lean
  `2875e0dfa76ed81e71d0df8cdd04973b96c711b1`, Batteries
  `18769424d1fbdc9c879be31a1c59d2f3aa5622b1`, Qq
  `18f91fdfbd847b5caa9f53cab0431d61a070bb7e` from the Lake manifest.
* Python 3.14.4 for measurement, Rust and Cargo 1.100.1, Ephyra 0.0.1
  from the locked Rust dependencies. The normal import and Lean workflow
  requires no Python.
* Clang 22.1.2 with the original frontend flags including
  `--target=x86_64-pc-linux-gnu -std=c++20 -pedantic-errors -ffp-contract=off`.
  Preserve the exact per-input includes, instantiations and external symbols.
  For the [upstream pin](Ring.md), first check both entries in
  `third_party/ring-span-lite/SHA256SUMS` and keep assertions enabled.
  Use GCC 15.2.0 and Clang 22.1.2 with C++20 at O0 and O2 for eligible
  native observations and the original threads and floating-point flags.

## Sampling units

1. Development uses the award tutorial, independent Trial programs, new
   small source variations, focused properties and supplementary draws.
   Progress on one of these programs does not count as transfer. The launch
   preservation suite is a separate regression gate. All original library
   results, proofs, negative controls, freshness checks and audits must pass.
2. Comparison uses the named launch judgments in the task inventory and
   the separate [generated input list](../verification/draws.tsv). Inputs
   are already known. Matching uses exact source bytes, declaration,
   specification, quantified domain, frame, exits, effects, costs,
   controls and budgets. Changing names for a robustness test creates a
   development case. Generated and hand-written denominators stay separate.
   A linked result, an open body, an open caller, a live cleanup guarantee,
   an adequacy result and a witness are distinct tasks. Give each task
   exactly one primary capability. Additional tags never multiply the weight.
3. Transfer uses only implementations and caller structures selected **after**
   recording the phase 5 commit, public imports, laws and tool budgets. The
   procedure below is fixed now. Select no concrete transfer source in
   development. Label self-authored cases as such.

Store the source and contract digests before invoking Lean. Check generated
cases against the manifest with this opt-in command from the root.

```sh
python3 scripts/framework_draws.py
```

The generator uses the launch order and [driver](../fuzz/proof_campaign.py).
Seeds 20261218 and 8731209 contribute six draws per family, 20261219 three
per family plus all 69 boundary cases. These are 309 inputs in 16 families,
308 distinct C++ files and 138 within-family normalized shapes. Count every
row, including duplicates. SHA-256 covers separately the emitted source,
the compact sorted JSON prediction and the driver's structure string.
Structure normalizes names, literals and spacing for diversity only. Preserve
every legacy paired control on the first draw of each family. Report the
actual seed, zero-based index or boundary index, number of fresh draws and
replays. Use a new regression directory and pin a copy of the tested CLI.
Reserve seed 71849361 (six draws per applicable generator) for fresh final
evaluation. Check digest overlap with all earlier draws before reporting
novelty. Keep overlaps in the all-input counts.

## Evidence and scoring

All selected positive cases enter the denominator before translation. The
eligible subset comprises cases within the declared profile whose independent
preconditions hold. Retain translation and coverage gaps on eligible C++.
Keep wrong claims, deliberately missing resources and stale files as paired
controls outside the positive success fraction. Non-native controls remain
in Lean or the model. Establish eligibility over **all** admitted orders
before native execution. Compare membership for fixed runs, native samples
and schedules. Require exact sets for complete companion searches. Report
incomplete DFS, coalescing and schedule exploration separately.

The first unchanged public invocation gets one attempt. Its allowed inputs
determine the class even when no hints happen to be used.

| Class | Input in addition to source, target and legitimate preconditions |
| --- | --- |
| Contract-only client | Public contracts with abstract views and matching link facts |
| Specification-only body | Declared mathematical model, representation and contracts for callees |
| Annotated | Also declared loop or protocol invariants and variants |
| Domain-assisted | Also additional mathematical or representation lemmas |
| Interactive | Manual proof steps, extra intermediate facts or repairs |
| Legacy | Launch proof or specialized proof generator |

Only a complete elaboration with every premise closed, matching source and
link, successful axiom and dependency checks, and no extra inputs can earn
automatic credit in the corresponding class. Never count a callee application
as a body proof. Require a fresh check with the legacy body and its specialized
implementation adapters unavailable. Check both the type and proof closures,
including private, opaque and generated helpers. If the new interface differs,
prove the original judgment from the new one without the old proof. Keep
universal safety independent of searches and positive witnesses. Require
separate evidence for reachability and live cleanup. Retain every failed
attempt with diagnostics, residual Lean goals and retry inputs. A false claim
needs a witness or a proved contradiction. An unsolved goal alone records a
proof gap. Use the earliest failed stage and distinguish unsupported translation,
unsupported semantics, missing contract, unmet precondition, unresolved goal,
refutation, timeout, infrastructure, audit failure, completed proof and witness.

Measure physical lines and lexical tokens after excluding comments and
layout from token counts. Partition specification, model, representation,
invariant, mathematical lemma, proof, client adapter, hint, generated and
shared code. Charge application-specific tactics, registries, templates and
generator logic to the application, including implementations in other files.
Separate generated output and the code that emits it. Count a common helper
once per family and role for the primary comparison and once globally for
shared totals. Show the marginal cost of an additional implementation or
client separately. Retain all historical costs when both paths coexist.
For matched tasks sum proof, adapter and hint tokens before and after within
each family and role. Report the median across families of (old − new) / old,
separately for bodies (target 50%) and routine callers (80%). Also give total
handwritten input including mathematical material, per-case counts, minima,
median, mean and worst case. List zero-baseline and new work separately.
Never drop an unproved migration to meet a target. A missing match prevents
a complete comparison.

Use one case at a time with one Lean worker for comparable timings. Label
parallel build, pilot and diagnostic timings separately. Use the original
options for launch proofs and at most 25 million heartbeats per command in
new comparison proofs, 240 seconds per Lean file or import stage for paired
measurements. Retain the launch driver limits for legacy Ephyra, including
the search fuel, nodes and timeouts specified per family. Use identical limits
on the corresponding new run. Distinguish cold dependency and project
builds, first invocation after dependencies are built and warm repeats.
Force fresh elaboration of measured roots even on repeats. Record wall time
per stage and overall, peak resident memory, available heartbeat counts and
artifact bytes. Label combined elaboration and kernel time when a separate
kernel measurement is unavailable. Report fresh kernel replay separately.
Repeat stress cases with 1, 2, 4, 8 and 16 operations, varying one of call
count, branch depth or live resource count while keeping the others fixed
where possible. Keep failures at every size.

## Transfer selection after the interface freeze

Select one new header in each of these three disjoint categories, plus an
application that uses two of the interfaces together.

* Array-backed storage with a different layout or boundary policy from both
  launch circular containers.
* Dynamically owned nodes with a new topology or mutation pattern.
* A lifetime-sensitive type with distinct construction, transfer and
  rollback or replacement paths.

Use the modeled C++20 fragment and ordinary native importer. Choose the
first candidate in each category with a written independent oracle, an
initial state, mutation, observation, failure and cleanup policy, a symbolic
state domain and finite resource accounting. Document provenance and
structural differences before trying import or proof. Require the whole
declared API, arbitrary legal finite composition, preservation of unrelated
state, two independently structured callers per header including recovery
or a boundary, and at least one external header and caller outside the
examples tree. The combined caller gets no implementation visibility.
New predicates, abstraction functions, invariant and decrease arguments,
protocol facts and mathematical lemmas are permitted in their declared
classes. Handwritten source traversal, private steps or an expected trace
disqualify an automatic caller.

Freeze all bytes, control cases, seeds and predictions in one commit before
the first test. Use seed 83712503 for the first independent client draws
and 83712509 for a reserved second round. Use six draws per generator plus
its fixed boundaries. Finish and preserve the entire first round before
diagnosing or changing the engine. Require at least two new implementations
with open operation proofs and automatic clients on the frozen interface.
If that fails, keep the first results, repair the general rule, recheck the
original cases and use a fresh selection in all categories after another
freeze. Report independent structures separately from parameter variations.
