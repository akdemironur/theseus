# Composition at a fixed continuation

The [controller](b1_composition_law.py) selects one of three proofs per
case. All use the public application definitions and fixed imported
translations. The operation, link, continuation and downstream observations
stay fixed. An independent audit checks types, proof dependencies, whole
module contents and the assumptions printed by the selected modules.

## Continuations

* A failed child closes Refuse with no calls, then Batch with one. A
  failed parent body closes one registration with two calls. The
  younger member must preserve the older one. Direct proofs handle each
  receiver individually. Explicit proofs use `Ordered.join`. Derivation
  uses `compose_sweep` with the available releases. Both examples keep the
  real catch and executions, giving normal results 42 and 24.
* Growth fixes the explicit copy loop, active destructor and prefix proof.
  The variable step starts at propagation and ends after retiring the
  index and temporary. The direct proof performs the propagation and
  leave steps. The explicit proof uses `Retirement.raised`. The derived
  proof builds a `Staged` value indexed by pending actions, continuation,
  stack, initial and final store and history. The last store may depend
  on the suspended exception. Both failure cursors feed the installed
  operation. Its linked caller returns 42. This varies a different step
  from the [cleanup comparison](b1_cleanup.md).
* Recovery composes private and guard releases. The direct proof joins
  paths and resource updates separately. Explicit composition uses
  `Fragment.bind`. `Route.replay` also checks the intermediate assertion,
  outside resources and exact remaining commands. The linked result
  retains both possible answers, 38 and 193.

The derived proofs admit silent prefix actions and a final path with an
arbitrary event word. They use supplied leaf proofs and actual pending
actions. They do not synthesize destructor effects. Controls check the
order, missing calls or events, owner preservation, cost, handler and
resumption where applicable. The growth audit includes `GrowthCases`
downstream. It excludes old completed operation and client results from
the selected proof dependencies, even when present in shared imports.

## Measured scope

Each entry counts comment-stripped tokens including assumption reports.
The first three columns cover the positive application module. The last
column includes the other generated modules, shared files and controls,
charged in each projection. Full totals overlap across slots.

| Case | Direct | Explicit | Derived | Full totals in the same order |
|---|---:|---:|---:|---|
| Child | 916 | 1308 | 1224 | 420968 / 421363 / 421279 |
| Parent body | 889 | 1283 | 1219 | 421047 / 421444 / 421380 |
| Growth | 4615 | 4478 | 5026 | 859432 / 859298 / 859869 |
| Recovery | 2152 | 2128 | 2630 | 468310 / 468289 / 468804 |

In the first two cases, the derived retirement step costs 51 tokens
against 135 and 115 for explicit composition. Charging the local provider
adds 378 tokens in both composition arms. Direct proofs have the lowest
total there. Explicit composition wins on growth and recovery. The
reader checks disjoint byte slices and reconciles their prices. Its
five support indexes are overlapping references, excluded from summation.

## Development checks

```sh
python3 -IB -W error verification/deterministic/test_b1_composition_law.py -v
```

Seven static tests check generation, price boundaries and rejection of
changed inputs. The [resolver](b1_resolver.md) binds the complete recipe.
With prepared imports, the 12 positive cases and their checks covered
48 projected modules and 186 assumption reports. All passed Lean 4.37.1
and named kernel replay. A single thread with 235 s and 12,500,000 KiB
per child took 171.81 s across selected commands including 53.57 s for
replay. Support preparation and rejected attempts are outside this
measurement. Development exposed competing names in the growth
imports, incomplete tactic traversal and a dependent elimination on the
action list. The final proof selects the relevant inputs of `Mini.Grow`,
uses the rebuilt provider, discharges the remaining jobs and rules out
an empty staged route. These are focused results without gate credit.
