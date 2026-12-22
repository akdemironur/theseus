# Exact outcomes across evaluation orders

From the project root, with the prerequisites in the [lowering guide](README.md),
use the existing native and typed projections together.

```sh
python3 -I -B tests/framework/lowering/project.py "$out" --check --orders
```

`--orders` includes checking. The first 16 modules are the base certificate.
The extension adds two exit-store modules, seven invocation modules and
ten modules for the converse and concrete results, followed by eight for
all initialized arguments. The command records
the sources, objects, commands and acknowledgements in `check.json`.

The [symbolic extension](symbolic.md) covers all initialized arguments in the same two layouts.

## Results at direct invocation

[AllOrders](AllOrders.lean) proves termination and the full set of
result and transition-count pairs for six inputs. The counts below
include binding and the final machine step.

| Argument | All possible outcomes | Exact step counts |
|---|---|---:|
| `for_sum(2)` | Returns 2 | 160 |
| `for_find(key)` with `key.value = 2` | Returns 2 | 144 |
| `for_sum(14)` | Returns 14 inside the final iteration | 310 |
| `for_sum(15)` | Returns 14 after the loop | 318 |
| `for_find(key)` with `key.value = 1` | Returns 6 after skipping index 1 | 282 |
| Reference to a record with an uninitialized member | Located indeterminate-read fault | 38 or 41 |

The last case is a model test. At `candidate == key.value`, reading
the member first faults at 38. Reading the candidate first consumes
three extra transitions before the same fault. `faultCosts` proves both
paths exist, excludes steps 39 and 40 as final costs for any result and
excludes normal return at any cost. Both fallbacks exercise a false
loop test. The largest sum is `0 + 2 + 3 + 4 + 5 = 14`.

The two calls returning 14 discriminate between exits that a return-value
check would conflate. At limit 14 the last addition suffices. At limit
15 the increment, failed retest and fallthrough cost eight more steps.
`EqualExit.sumLastProfile` certifies 309 steps after binding independently
of the earlier profiles. `sumLast` adds the invocation step. Only
`distinctCosts` uses the proof for limit 15. It establishes both paths and
excludes each exchanged cost for **every** possible final outcome.

## Correspondence in both directions

[Reflect](Reflect.lean) inverts an imported step at the image of a
typed configuration. A comparison admits exactly the two operand
orders. For other commands, the complete successor list coincides
with the fixed successor list under the scalar restriction below.
The existing forward proof supplies a successor in that list.
`Prefix.reflect` applies this argument to each step in succession.
Orders may vary between comparisons.

[EntryReflect](EntryReflect.lean) adds the binding step, including
binding faults. `steps_iff` states equality of finite reachable sets
at each exact step count after mapping typed points to imported states.
`final_iff` preserves the actual outcome, including fault location.
`outcomes_iff` drops the step count. Every matched endpoint also admits
a walk with an empty ledger word. The argument requires the selected
dispatch, runtime evaluation, an evaluated argument, an empty caller
continuation and no pending class destructors. The [direct](EntryReflectDirect.lean)
and [checked](EntryReflectChecked.lean) routes have the same six
statements for value and reference arguments.

## The scalar restriction

`ScalarOrders` excludes one pattern at every reachable typed point.
The pending instruction must never be equality on two pointers for
which `Memory.unspecifiedEq` holds. This is a condition on source
prefixes alone. In the six results above it is proved from the input.

[ReflectNegative](ReflectNegative.lean) constructs a store with two
complete blocks. An equality instruction receives a pointer one past
the first and a pointer to the start of the second. There are no
pending destructors. The target permits both true and false. The
reference comparison computes false, so no typed move matches the
true result. This hand-built intermediate state shows why `Clean`
alone is insufficient. It makes no claim about reaching the state
from either well-typed loop.

## How the concrete certificates work

[Profile](Profile.lean) checks both orders at a scheduling point and
steps only through order-independent instructions until the next cut.
The two continuations must reach the same complete typed state before
sharing the rest of the proof. The final two branches may take different
numbers of steps. The checked conditions imply the scalar restriction,
a bound for **every** prefix and an exact equivalence for finite
outcomes. [Profiles](Profiles.lean) supplies the input stores, expected
results and lengths between cuts. Candidate lengths came from tracing
the typed evaluator. Kernel conversion checks both successors and their
entire endpoints. An omitted order, extra choice in a deterministic
interval or incorrect result can leave an equality unproved.

[EntryComplete](EntryComplete.lean) uses the prefix bound to prove
accessibility of the source transition relation after binding. Reflection
gives a bound on all imported prefixes, including invocation. A second
induction on this bound proves accessibility of the imported transition
relation. These termination claims require a certificate for the specific
input. The general finite correspondence has no termination premise.

[ReflectAudit](ReflectAudit.lean) checks all local payloads, excludes
the earlier one-path witnesses from these proofs, separates the two
dispatch routes and checks that the concrete source profiles have no
dependency on target steps, native code or lowering correctness.
The trusted Clang projection and the [fragment limits](README.md#input-and-trust)
are unchanged.

## Focused evidence

The original ten additional modules occupied 33,583 source bytes and 1,864,376
object bytes. One development observation against the existing projection
and base imports took 25.74 seconds across the ten elaborations and
19.27 seconds for ten named kernel checks. The 35-module plan was
checked separately for coverage and order. The timing covers only the
ten additions. Three deliberately invalid certificates left unsolved
goals for a single fault cost, a wrong normal return and a misplaced cut.

The sixth input and its dependency checks extend two of those modules,
[AllOrders](AllOrders.lean) and [ReflectAudit](ReflectAudit.lean).
With the existing imports, their two elaborations took 6.17 and 7.62
seconds. The two named kernel checks together took 5.86 seconds. All
nine axiom reports use only the three standard assumptions. The
first 35 of the current 43 modules include both updated files.
