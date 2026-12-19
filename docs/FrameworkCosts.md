# Recounting open proofs and caller support

Use a project built from the same sources as the measurement plan and
a pristine export of the launch revision. The scripts use one Lean thread
and a fresh output directory. No proof timing or success fraction comes
from this count.

```bash
set -euo pipefail
export THESEUS_BASELINE=/path/to/launch
plan=verification/measurement-framework.json
work=$(mktemp -d)
python3 -B scripts/framework_cost.py "$plan" "$work/cost" \
  --baseline-source "$THESEUS_BASELINE"
python3 -B tests/framework_cost.py --calibrate "$work/cost"
python3 -B scripts/framework_measure.py effort \
  --baseline-source "$THESEUS_BASELINE" \
  --replacement "$work/cost/spans.json" > "$work/paired"
python3 -B scripts/framework_measure.py effort \
  --baseline-source "$THESEUS_BASELINE" \
  --replacement "$work/cost/replacement.json" > "$work/whole"
```

Set `plan` to the complete measured comparison. A pilot plan also works
for complete bundles of targets, for instance
`verification/measurement-direct.json`. Only a full plan can be passed
to the final two commands. The calibration checks that the two reference
tasks charge precisely the same declaration lines and roles as the
archived direct pilot. Run it on a plan containing those tasks.

## How the numbers are formed

The saved `Query.lean` imports the declared proof and link modules. It
uses the same `verification/Ranges.lean` traversal as the launch inventory,
following types, proof terms, opaque values and inductive constructors.
It also records the compiled module import graph. One line of
`terms.jsonl` describes either an import edge list or a declaration with
its defining module, source range and dependencies. `inputs.json` records
the plan, policy, scripts and inventory digests. The charge files pin the
current contents of every counted source.

* `spans.json` applies the launch declaration ranges and role policy.
  It adds proof adapters, any named hints, and the full source of
  application-specific tactic or registration modules, including code
  erased at elaboration. The launch specification and generated intervals
  remain charged even if the proof no longer consumes them. An edit to a
  generated input is an error. In a changed source a retained specification
  must be found by an exact, unique sequence of the original lines.
* `replacement.json` additionally counts **every line** of every newly
  introduced application module imported by the measured open roots.
  Otherwise unattributed lines are charged as adapter work. This includes
  imports, sibling proofs and code present solely to support a second
  application. This sensitivity check can substantially overstate the cost
  of either individual caller. A family and role still pays for each line
  once.
* `coverage.json` records the roots, retained and replaced bindings, source
  modules charged in full and shared dependencies. Review both module lists
  for helper costs. The launcher does not infer whether a declaration is
  mathematical by looking at its proof. The inventory's naming and overlap
  rules classify the range. Mixed-purpose modules require human review.
* `effort.json` contains both comparisons and the separate caller and link
  tables. The denominator stays fixed for every measured comparison.
  Mechanical work combines proof, hint and adapter tokens. Authored work
  includes the mathematical categories as well. Generated code and shared
  infrastructure are reported separately.

## Applications outside the matched open claims

The checked-in `verification/cost-policy.json` records supplemental caller
labels and their link module, linked theorem and open proof. The link must
use the named open proof. Charge the open proof and its imports, leaving
implementation evidence to its own scope. The link table counts reachable
declarations defined in each corresponding link module. This counts the
wrappers separately from their callees.

The `callers` table uses whole new application modules. `callers_by_span`
uses declaration ranges plus registrations. Both show the standalone charge,
the union across the listed callers and the incremental charge after removing
all matched physical lines. A shared proof used for two implementations may
have no marginal proof cost. `supplemental.json` saves the underlying
whole-module rows for callers and the wrapper rows. These costs do not
increase the matched denominator.

The history extractor replaces the three launch source witnesses. Its
new caller must be a real dependency of the link. The weighted ring link
checks a method fact inline, so charge the containing declaration as an
adapter. Other retained launch input witnesses are charged wherever the
same names occur in the new link closure. Missing inputs, unused binding
replacements and unreachable hints fail the count. The optional `files`
mapping in the policy adds explicit task charges using the meter range
format, for instance for generators outside Lean. Only generators actually
used to produce a measured input belong there. Opt-in campaigns, negative
controls, standalone witnesses, diagnostics and separate historical versions
of the proofs retain their own accounting.

The meter and project dependency tests separately check type preservation,
module isolation, source freshness, the proof allowlist and successful
linking. A dependency count on its own gives no evidence of a valid
migration. Rebuild all affected modules before repeating the count.

To inspect shared overhead run
`python3 -B scripts/framework_shared.py "$work/cost"`. It assigns each
physical line first to the matched comparison, then to the additional
callers, then to remaining modules under `Theseus/Framework`. The table
checks the matched total against the meter. A module serves only one
reporting category here, even if it implements more than one mechanism.
The source hash and category of each module are available for review.

## First integrated development measurement

The [full plan](../verification/measurement-framework.json) covers nine
body tasks and twelve caller tasks, with 27 theorem targets in 19 source
sets. Each target closed twice in its declared class. All the legacy
proofs closed as well. The new arm uses exactly the same judgments.
The independent audit module imports the old statements to check
assignability only after compiling the fresh open proof. The caller,
header and postcondition are rechecked at the link.

Of the 27 targets, six used public contracts, two used declared
specifications and nineteen needed interactive work. The six contract
targets are the Reference, Guard, both Unique and both Ring callers.
The specifications alone suffice for individual steps in the Reference
and Cell bodies. Reference needs an adapter for its original body type,
and Cell also requires a manually proved method. This leaves **six
automatic tasks of 21**, all callers. No interactive completion is
reported as a first automatic attempt. The six contract-only tasks
also have application-specific infrastructure charged below.

The meter checks every stage against a common heartbeat budget. These
measurements cover the submitted proofs. They cannot estimate the time
needed to find a proof on the first attempt.

### Matched mechanical tokens

The primary count follows the declaration ranges used at launch. The
sensitivity column charges whole new application modules, including
unrelated declarations in the same module. Each family pays once per
physical line per role. Positive percentages indicate less input.

| Role | Family | Launch | New | Reduction | Whole modules | Handwritten total before → after |
|---|---|---:|---:|---:|---:|---:|
| body | Cell | 1,724 | 719 | 58.3% | 976 | 1,937 → 933 |
| body | Guard | 9,962 | 2,051 | 79.4% | 2,815 | 11,756 → 3,713 |
| body | IntList | 45,686 | 31,430 | 31.2% | 34,046 | 49,468 → 34,996 |
| body | Mini | 105,370 | 100,823 | 4.3% | 103,313 | 112,385 → 110,067 |
| body | Queue | 24,127 | 12,241 | 49.3% | 12,774 | 28,359 → 16,892 |
| body | Reference | 1,261 | 155 | 87.7% | 202 | 1,472 → 366 |
| body | Reverse | 11,633 | 1,395 | 88.0% | 1,479 | 13,379 → 2,792 |
| body | Search | 23,151 | 22,053 | 4.7% | 23,290 | 25,133 → 23,635 |
| body | Unique | 29,792 | 11,203 | 62.4% | 11,828 | 31,554 → 13,621 |
| client | Guard | 4,261 | 985 | 76.9% | 1,044 | 5,180 → 1,834 |
| client | Mini | 46,831 | 48,620 | -3.8% | 49,788 | 57,273 → 58,804 |
| client | Queue | 13,228 | 2,765 | 79.1% | 2,897 | 14,780 → 4,317 |
| client | Reference | 77 | 27 | 64.9% | 49 | 170 → 120 |
| client | Ring | 38,344 | 38,134 | 0.5% | 42,010 | 41,390 → 41,298 |
| client | Search | 14,335 | 15,258 | -6.4% | 15,673 | 15,937 → 16,860 |
| client | Unique | 29,682 | 21,787 | 26.6% | 22,664 | 31,121 → 23,226 |

The median reduction was **58.29%** for bodies and **26.60%** for
callers. The first exceeds the 50% target. The caller result misses
80%. Counting whole new modules gives **47.06%** and **23.64%**.
The median reductions for all handwritten input are 51.83% and 25.37%
using declaration ranges. No matched family has a zero baseline.

The Ring caller still pays for the window proofs, iterator and endpoint
rules. Mini still pays for two failure paths and recovery, while Search
retains iterator-specific dispatch and frame lemmas. The exact Queue
types refer to the old check lists. Both proofs are charged for those
inputs and are classified as interactive. The two separate source-only
Queue applications are outside this denominator.

| Task | Launch | New | Reduction | Whole modules | Handwritten total before → after |
|---|---:|---:|---:|---:|---:|
| cell.body | 1,724 | 719 | 58.3% | 976 | 1,937 → 933 |
| guard.body | 9,962 | 2,051 | 79.4% | 2,815 | 11,756 → 3,713 |
| guard.client | 4,261 | 985 | 76.9% | 1,044 | 5,180 → 1,834 |
| intlist.body | 45,686 | 31,430 | 31.2% | 34,046 | 49,468 → 34,996 |
| mini.body | 105,370 | 100,823 | 4.3% | 103,313 | 112,385 → 110,067 |
| mini.client.history | 30,723 | 33,043 | -7.6% | 34,002 | 41,165 → 43,227 |
| mini.client.rollback | 35,853 | 35,403 | 1.3% | 35,704 | 42,773 → 42,323 |
| queue.body | 24,127 | 12,241 | 49.3% | 12,774 | 28,359 → 16,892 |
| queue.client.a | 13,044 | 2,617 | 79.9% | 2,683 | 14,596 → 4,169 |
| queue.client.b | 12,942 | 2,515 | 80.6% | 2,581 | 14,494 → 4,067 |
| reference.body | 1,261 | 155 | 87.7% | 202 | 1,472 → 366 |
| reference.client | 77 | 27 | 64.9% | 49 | 170 → 120 |
| reverse.body | 11,633 | 1,395 | 88.0% | 1,479 | 13,379 → 2,792 |
| ring.client.weighted | 28,842 | 32,574 | -12.9% | 40,919 | 31,888 → 35,738 |
| ring.client.window | 19,775 | 17,461 | 11.7% | 40,557 | 22,362 → 20,388 |
| search.body | 23,151 | 22,053 | 4.7% | 23,290 | 25,133 → 23,635 |
| search.client.cursor | 14,120 | 15,043 | -6.5% | 15,673 | 15,722 → 16,645 |
| search.client.pointer | 14,124 | 15,047 | -6.5% | 15,673 | 15,726 → 16,649 |
| unique.body | 29,792 | 11,203 | 62.4% | 11,828 | 31,554 → 13,621 |
| unique.client.a | 18,844 | 15,223 | 19.2% | 20,167 | 20,283 → 16,662 |
| unique.client.b | 26,554 | 20,582 | 22.5% | 22,048 | 27,993 → 22,021 |

### Physical union across tasks

| Category | Launch lines | New lines | Launch tokens | New tokens |
|---|---:|---:|---:|---:|
| spec | 1,013 | 1,020 | 17,099 | 17,176 |
| model | 203 | 229 | 2,915 | 3,218 |
| representation | 401 | 405 | 6,821 | 6,931 |
| invariant | 164 | 157 | 3,195 | 2,843 |
| lemma | 322 | 437 | 4,371 | 6,281 |
| proof | 18,667 | 14,378 | 331,158 | 254,391 |
| adapter | 3,406 | 3,029 | 63,734 | 51,621 |
| hint | 0 | 0 | 0 | 0 |
| mechanical | 22,073 | 17,407 | 394,892 | 306,012 |
| authored | 24,176 | 19,655 | 429,293 | 342,461 |
| generated | 30,229 | 30,229 | 321,150 | 321,150 |

Zero separate hint tokens means the hints are already in a charged
proof or adapter. The generated translations are the same on both sides.
Open claims and their source inputs are the matched scope. Public views,
legacy caller rules and retained mathematical facts remain charged.
Independent witnesses, link wrappers, extra callers and the framework
are reported separately. In the whole-module count, the 22 additional
caller rows together require another 1,003 mechanical lines and 11,200
mechanical tokens after removing matched work. This is the union of
their dependencies, including shared application-specific helpers.
See the per-caller entries of `effort.json` for standalone and marginal
costs. The two tables cannot be added to compute a repository total.

### Development performance

The identical meter order used one target at a time and one Lean worker.
The machine also ran other development checks. Dependencies were built.
Each pass re-elaborated measured files into a fresh output directory.
The launch arm took 435.87 seconds in total and the replacement arm took
490.17 seconds. These wall times include process startup and audits.
The latest harness also pins shared and transitive sources at preflight.

| Arm | Pass | Min s | Median s | Mean s | Max s | Worst target | Max KiB |
|---|---|---:|---:|---:|---:|---|---:|
| launch | fresh | 4.96 | 6.96 | 8.03 | 22.95 | Client.callerWeighted | 1,915,940 |
| launch | repeat | 4.89 | 6.61 | 7.92 | 22.54 | Client.callerWindow | 1,916,348 |
| framework | fresh | 5.31 | 8.16 | 8.96 | 23.39 | Client.callerWindow | 2,024,084 |
| framework | repeat | 5.31 | 8.16 | 8.88 | 23.54 | Client.callerWindow | 2,036,092 |

Use the stage records for import, elaboration with kernel checking,
proof profiles, artifact sizes and audit times. The proof and link
stages include elaborator work. A fresh kernel replay has its own
command and is outside this timing comparison.

## Search after removing fixed source locations

The [relocatable provider](Search.md) adds definitions for reading
the actual header sites and specializes a common traversal to the original
dictionary. The [policy](../verification/cost-policy.json) charges the
extra provider and source table to the body, including the code used only
during elaboration. The generalized operator proofs are charged through
the traversal. They take the place of the original operator laws in the
dependency count.

| Search body | Launch | First measurement | Relocatable |
|---|---:|---:|---:|
| Mechanical tokens | 23,151 | 22,053 | 23,422 |
| All authored tokens | 25,133 | 23,635 | 25,004 |
| Mechanical tokens at whole-module scope | 23,151 | 23,290 | 24,986 |

The additional 1,369 mechanical tokens bring this task to 1.17% above
launch. None of the other 20 matched task totals changed. The median
mechanical reductions remain 58.29% for bodies and 26.60% for callers.
The body median clears the 50% engineering goal. The caller median
misses the 80% goal. The whole-module sensitivity gives 47.06% and
23.64% respectively.

The elaborator supplies only changed labels.
A separate proof checks the complete resulting definitions. The
[native replay](../tests/framework_search_sites.py) covers renamed
locals, transitive input changes, independent declarations, comments
and a changed operator rejected at definition equality.

## Integer locals across owners

The mixed client experiment keeps the existing matched inventory. These
two new source files and their proofs are additional development work.
The whole-file charges below use `framework_measure.WORD` after comment
removal. Each [application module](../Theseus/Applications/Mixed/) appears
once. Physical lines include comments and blank lines.

| New application work | Lines | Tokens |
|---|---:|---:|
| List public rule adapters in List | 88 | 1,173 |
| Handle table and destructor in Owner | 65 | 638 |
| Handle adapters in Methods | 111 | 1,502 |
| Registration in Register | 10 | 60 |
| Both open statements, imports and invocations in Clients | 22 | 159 |
| Links, implementation use and adequacy in Link | 32 | 238 |
| Independent witnesses in Witness | 17 | 96 |

The list adapter reuses the earlier list binding, frame, update and
lifetime facts. Both links consume previously proved APIs. These figures
describe marginal costs only. The two new applications have no launch
denominator. Generated translations, campaign generation and rejection
controls are outside this table.

The matched declaration count after the change reproduced the earlier
medians of 58.29% for bodies and 26.60% for clients. Including authored
mathematical work gives 51.83% and 25.37%, respectively. The shared
dependencies charged to the matched groups increased from 22,218 lines
and 289,625 tokens at the relocated Search measurement to 22,965 lines
and 298,630 tokens. The [shared cost script](../scripts/framework_shared.py)
also counts new framework files outside the matched dependencies.

### Public class views of the same programs

These are additional proofs of the two mixed-local applications above.
Count each file in full using the same comment stripper and lexical
counter. The provider adapters reuse the existing table rules and the
links reuse the implementations and witnesses.

| Additional application work | Lines | Tokens |
| --- | ---: | ---: |
| Public states, signatures, effects and costs in ClassModels | 58 | 344 |
| Representation and existing-law adapters in ClassProviders | 71 | 789 |
| Both statements, imports and invocations in ClassClients | 23 | 177 |
| Implementation use, links and safety in ClassLink | 25 | 231 |

The generic files PublicClass and Restriction add 193 lines and 2,053
tokens of shared definitions and proofs. The
[development evaluator](../scripts/evaluation_classes.py) and
[mixed-local generator](../fuzz/mixed_locals.py) remain evaluation
code. No additional launch match or independent source is claimed.
