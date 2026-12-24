# Deterministic verification stress tests

The [driver](../scripts/framework_stress.py) generates source files and
Lean statements at sizes 1, 2, 4, 8 and 16. All four families are
development inputs. Every case is eligible. Repetitions and size variations
are measurements of the same recipes and receive no transfer credit.

## Reproduction

Use the [frozen protocol](FrameworkProtocol.md). Measure cold dependency
and project builds separately in a fresh checkout. Keep the resulting
dependency objects in place. Run one driver at a time without competing
jobs for the final comparison. Use unused output paths.

```sh
lake build Iris
lake build theseus Theseus
python3 -B tests/stress_controls.py
d=$(mktemp -d)
python3 -B scripts/framework_stress.py --run "$d/paired"
python3 -B scripts/framework_stress.py --check "$d/paired"
cat "$d/paired/summary.md"
```

The default plan has 40 measurements. `--smoke` checks only the two
endpoints on each axis with no warm repeat. `--borrowed` selects both
client axes with repeats. `--spot` runs just the two-level nested case.
`--neighbor` checks the nine-call input next to the original eight-call
success. Supply the same option to `--run` and `--check`. The deterministic
test in `tests/stress_controls.py` checks the nested case and rejects
modified source, shortened proof artifacts, missing audit output, omitted
controls, damaged profiles and altered reports. Neither script invokes
Ephyra.

For a historical comparison, build a separate export of the given revision.
Point `THESEUS_PROJECT` to its absolute root when calling the **current**
driver. For instance, given an already built export of `8db523b` in
`$old`, the command below retains failed measurements and finishes the
remaining sizes. It returns a nonzero exit status when any row fails,
including an expected historical timeout. Checking those results validates
their evidence and also returns nonzero for the failures.

```sh
THESEUS_PROJECT="$old" python3 -B scripts/framework_stress.py --run "$d/before" --borrowed
THESEUS_PROJECT="$old" python3 -B scripts/framework_stress.py --check "$d/before" --borrowed
```

## Measured work

| Axis | Primary proof | Changes at size N | Fixed work |
|---|---|---|---|
| updates | Open reference body | N consecutive increments | One live input, one caller, no branch |
| depth | Open reference body | N nested integer guards, from x < N down to x < 1 | One possible increment, one live input, one caller |
| calls | Abstract caller | N pushes, each checked by a separate early-return guard | One queue, one 16-cell buffer, depth one |
| live | Abstract caller | N additional live scalar locals | One queue, one 16-cell buffer, one failed pop into the oldest scalar, one guard |

For the first two axes `cpp_verify using link` proves a `cpp_ref` specification
for every linked program and every representable signed input. The straight
line also requires the final sum to fit. All intermediate additions then
fit. Each failing guard in the nested example is feasible for some input.
A separately compiled open `cpp_client` proof checks a main starting from
zero. The table counts the measured header and treats this caller as one
fixed external call.

The other axes use `cpp_client` given only the imported program, the
abstract public view, its contract and a main specification. The queue
constructor and destructor occur once each and are excluded from the
method count. The live count includes the borrowed array and record as
two source objects. Each fresh scalar contributes a separate allocation.
An unsuccessful pop must preserve the oldest scalar's value 23. Every
allocated object must be accounted for during cleanup. The depth count
is syntactic nesting. Consecutive guards increase source size and branch
count, without increasing depth. Each successful push also lengthens the
logical sequence. A fixed 16-element capacity avoids a change of policy
at any measured size.

The budget is 25 million Lean heartbeats per command and 240 seconds
per stage. Every timeout stays in the table. Each paired input runs in a
new directory, first and then warm, using one Lean worker. Both runs regenerate
the library and linked translation, recheck native import freshness, and
force re-elaboration of all measured modules. No proof output is reused
between rows. Warm refers to filesystem and executable caches. Rebuild
dependencies after source or toolchain changes.
Only the independent execution witness increases the recursion depth.

A first failure stops that row. Subsequent sizes still run. Credit requires
both open and linked proofs, normal-result adequacy, an independent kernel
execution witness, an exact outcome theorem, the rejection and refutation
of a wrong result, axiom and transitive dependency checks, and fresh kernel
replay. The witness uses 8000 steps and is never imported by an open or
linked proof. A rejected tactic invocation alone establishes no refutation.
The dependency checks require the actual source rules or public method
rules, prevent opening implementations in clients and reject search and
witness dependencies in universal verification.

## Reading the output

`plan.json` contains the complete ordered inventory and budgets before
the first row. `machine.json` records tool versions, CLI digest and host
configuration. Keep the checkout identity with the run, especially for
source exports. `summary.json` retains measurements and distributions by
axis and repetition, including timed failures. The Markdown table gives
one row per attempt. `stages.json`, logs, profiles and Lean files in each
case directory explain the row. Rechecking recomputes inputs, recipes,
hashes, controls and the summary. Rerunning verification requires `--run`
and a new destination.

* C++ tokens count the measured source only. The manifest gives physical
  lines, tokens and SHA-256 for every file, including the extra main or
  shared header. Counts use the common comment-aware lexical metric.
  Specification tokens cover the primary theorem through its result type.
  Invocation tokens include `:= by`. Additional hint tokens are zero.
  These are generated statements and scripts. The driver's own line and
  token costs appear once in the plan. These inputs provide no evidence
  of a reduction in handwritten work.
* Proof wall time includes process startup, imports, elaboration, kernel
  checking and serialization. The raw Lean profile includes rounded self
  times. Replay starts a new `leanchecker` on the proof module. Full replay
  includes all generated modules and is a separate stage. Overall wall
  time includes both replays, import checks, audit and rejected control.
  Peak RSS comes from GNU time. A killed process may have no RSS sample.
  The table reports the primary `.olean` size. Per-stage artifacts have
  independent sizes and hashes.
* HB sums disjoint profiler samples under `Elab.async` and
  `Elab.definition.value`. The pinned Lean profiler starts with raw
  `IO.getNumHeartbeats` values and its Firefox exporter multiplies by
  1000. Dividing sample weights by one million gives `maxHeartbeats`
  units. This omits unprofiled parts and the frontend wall clock.
  Missing samples are marked with a dash. The raw threshold is 100000.
  Keep the JSON profiles when investigating growth.

## Development diagnostics

The two-level case on `6f0d9b6` first stopped with `x < 2` and an open
`Source.Body` goal for a singleton block containing a branch at
`adjust.hpp:4:7`. Depth one succeeded. `8db523b` added a fallthrough rule
that executes both branches, enters and leaves the real lexical block and
passes the resulting value to the untouched suffix. The same source
then passed both automatic proofs and the independent checks.

The original borrowed tactic repeatedly reduced projections of the entire
earlier scope and model during unification. On the development host eight
pushes took 46.55 seconds and sixteen live locals took 54.76 seconds in
the primary proof command. `Meta.whnf` accounted for about 817510 of
829359 profiled units and 907995 of 948983 respectively. Sixteen pushes
timed out after 240 seconds. At `a9b2b7a` the tactic reduces the scope,
allocation cursor and each object's current state before the next plan
step. Lean rechecks definitional equality. The program, method contracts,
array payloads and semantic rules are unchanged. This avoids repeated
expansion across calls. It leaves pairwise separation and cleanup work
for large numbers of independent objects.

[Development results](StressResults.md) include the original proof and
import timeouts, repeats on the unchanged inputs, and the minimized
nine-call and two-level nested checks.
