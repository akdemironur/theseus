# Evaluation order and the scope of an exclusion

Theseus targets hosted C++20 on x86-64 Linux, LP64. For an elaborated
program `p`, an observation is a whole `Outcome`. Normal integers,
diagnostic faults with source sites, and termination are distinct. Reaching
an unsupported operation is a coverage failure. An order of internal events
can explain an observation without being observable itself.

## What is established?

| Question | Evidence | Remaining obligation |
| --- | --- | --- |
| Does the model implement N4861? | The clause analysis below justifies the scalar fragment and the four expected sets. | Review against the standard, including language ambiguities. No proof identifies all C++ executions with Lean executions. |
| Are executable steps permitted? | `step_sound`, `successors_sound`, `choices_sound` and `Trace.realize` give derivations in the indicated relations. | The relations share primitive operations such as integer arithmetic and memory lookup with the executable. |
| Are all permitted steps executable? | `step_complete` covers the fixed policy. `choices_complete` covers every ready reduction. `successors_complete` covers every unrestricted machine step when its expansion was uncut. | The context theorem is for one scalar activation. No theorem normalizes all older machine paths into context traces. |
| Did the search cover the modeled runs? | `explore_sound` always preserves positive membership. With no fuel, node or arity cutoff, `explore_iff` equates membership with `OutcomeOf`. | Search completeness has no implication for a missing semantic rule. A cutoff is inconclusive about absent outcomes. |
| Was the input translated correctly? | `lower_iff` and `region_iff` prove recognition on the typed **Lean** AST. [Frontend checks](../tests/frontend.lean) separately inspect the four Clang translations, including binding, implicit casts, grouping and locations. | Parsing, overload resolution, typing, JSON and its translation remain trusted. The hand-built programs use readable local names. No source-to-core equivalence theorem is claimed. |
| Did local compilers agree? | The [defined family](../fuzz/tests/differential/evaluation_order.rs) checks native membership and exact model sets against independent predictions. | A native sample need not witness every order. Exit codes suffice only for these bounded integer results. No fault-capable source is a native oracle. |

## Fragment and assumptions

[Form](../Theseus/Evaluation.lean) describes one expression region.
Use a well-typed elaborated tree over bool and the modeled signed and
unsigned int and long types. Leaves are literals, variable designations
and direct nullary free calls. A unary free call consumes its sole argument
after that argument completes. A direct reference parameter consumes a
location. A by-value parameter receives the result of the explicit
conversions in its argument. The allowed conversions are NoOp,
LValueToRValue, IntegralCast and IntegralToBoolean. The root of an added
region is an unsequenced arithmetic, bitwise or comparison operator with
at least one invocation in its tree. Nested operators may also be comma,
shifts and logical AND or OR. Ordered roots use ordinary descent.

The language argument assumes a single thread, no signals or coroutines,
no volatile or external effects, stable bindings and live, initialized
referents for defined reads. Function bodies and exception handlers must
themselves have justified semantics. The region test examines expressions,
not the transitive bodies of callees. It cannot certify those assumptions.
The four examples have only integer assignments, returns and an integer
throw with an exact handler. Receivers, multi-argument parents, class
materialization, exposed stores and increments are outside the new grammar.
An unsupported region may still execute by other machine rules.

Under [intro.execution]/7–11, choosing a traversal order does not create
a sequenced-before edge between unsequenced operations. In particular,
`x++ + x` has a conflicting write and read. The frontend conservatively
rejects this class, including some nonconflicting inputs. The core grammar
separately excludes these operations. [Form.effects](../Theseus/ScalarEffects.lean)
proves that every action in any prefix is a call or a restricted primitive.
`Primitive.segment_memory` rules out even a transient memory change at a
live state of a primitive segment. `Trace.memory` lifts preservation to
call-free prefixes. These results place writes inside calls. They do not
establish safety of arbitrary code inside a call.

The body of a call runs without resuming this caller until return or
abrupt transfer. We use the non-interleaving interpretation stated in
[N4861 intro.execution/11 and footnote 45](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#11).
The draft's pairwise wording motivates an explicit assumption here.
[CWG 2466](https://cplusplus.github.io/CWG/issues/2466.html) later used
all-before or all-after wording. No coroutine rules are imported.
An outside body may still run during argument preparation. The initializations
of *different parameters of the same call* are indeterminately sequenced
as units under [N4861 expr.call/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8).
The existing indexed argument permutations
preserve this grouping, with the postfix receiver first. Thus
`pair(g(x),h(x))`, taking both arguments by value, cannot put the body
of h between g and its argument load. This does not constrain h in
`id(g(x)) + h(x)`.

## Which argument events does the machine realize?

[ArgumentEvents](../Theseus/ArgumentEvents.lean) gives a separate source
rule for flat integer arguments. Pick any remaining argument occurrence,
perform its loads, writes and value capture, then repeat in the resulting
memory. Capture marks the end of that group. Positions distinguish repeated
expressions even if their syntax and storage coincide.

For a direct call with by-value `int` parameters, `ValueCall.events`
equates the legal traces with observations of `Step .all` up to the pending
invoke. `path_iff` also characterizes every machine endpoint at that step
count. `gather_iff` shows that the computed values reach the correct formal
positions and the saved stack survives. The fragment admits integer literals,
loads, `x++` and `++x` on live integer objects. Every order must complete
without overflow or a fault for the machine-to-source implication. A single
legal source trace suffices for the other direction. The proof ends before
parameter binding and execution of the body.

The [imported calls](../tests/argument_events.cpp) include `pair(x, ++x)`
and `triple(x++, x++, x++)`. Starting at zero, evaluating the middle
argument first and the left argument next gives formal values `1, 0, 2`
and leaves `x` equal to three. The [Lean tests](../tests/ArgumentEvents.lean)
also rule out overlapping reads. The [CLI test](../tests/argument_events.py)
checks the six possible triples and the nested calls in the
[pixel filter](../tests/argument_events.cpp#L6). The three nested calls can
return a weighted average of 75, 100 or 125 for inputs 0, 100 and 200.
Reading into three locals first always gives 100. These nested calls
exercise the interpreter beyond the flat fragment.

## From a region to machine steps

[Ready](../Theseus/Scalar.lean) is an inductive reduction-context
specification. Residual children hold either pending work or a completed
value. At a free join either operand can reduce. At comma and shifts the
left must finish first. Logical operands use the contextual Boolean value
of the left to gate the right. A skipped right operand produces no events.
An application consumes the original left and right results in syntactic
order, even for subtraction and division. This implements the value
dependencies of [intro.execution]/10, [expr.comma]/1, [expr.shift]/4,
[expr.log.and]/1–2 and [expr.log.or]/1–2.

[choices](../Theseus/ScalarChoices.lean) enumerates a frontier, one action
and its continuation per alternative. `fixed_first` proves progress and
identifies the first action with the deterministic policy on an unfinished
residual. [Trace](../Theseus/ScalarTrace.lean) permits arbitrary effects at
that boundary. `trace_choices_iff` preserves the entire event sequence and
both endpoint states. Occurrence paths remain stable as siblings reduce.
`Trace.nodup`, `Trace.ordered`, `Trace.left_before_right`,
`Trace.short_circuit` and `Trace.abrupt_last` hold for every finite prefix,
including nested gates.

[Performs](../Theseus/ScalarExecution.lean) instantiates an action with
ordinary machine steps. `Segment` requires the suspended continuation below
every active instruction and cannot advance through its own return site.
A completed trace gives a machine derivation by `Trace.returned` or
`Trace.stopped`. The latter can still propagate into an enclosing handler.
`raised_iff` removes the abandoned activation even when the next step is
cleanup or termination. [Performs.load_iff](../Theseus/ScalarResults.lean)
identifies the exact memory read on a successful conversion.
`numerical_fault_iff` gives the sole successor for an integer operation
whose primitive reports UB. An unsupported primitive stays distinct.

The additional `scalarOrder` entry coexists with the fixed policy, whole
operand alternatives and older call schedules. They can give multiple
witnesses for a single observation. `resume_successors_iff` characterizes
every continuation choice after entry. Entry and resumption use the same
ordinary instruction stack. Whole-program results below quantify over
**all** unrestricted machine paths, including the older alternatives.
Further work includes a general decomposition of arbitrary whole-machine
paths into context traces, including nested abrupt propagation through
unrelated continuations. No such converse is assumed in the exact-set proofs.

## Regression derivations

* [Direct load](../examples/order_load.cpp). Write G for the body setting x
  to 1 and returning its identity, L for the caller's read, and H for the
  body setting x to 2 and returning 0. After erasing inert events, G must
  precede L by [stmt.return]/2, [expr.call]/14 and [conv.lval]/3.
  H G L and G L H give 1. G H L gives 2. No other value is possible.
* [By-value identity](../examples/order_load_id.cpp). Insert the identity
  body I after L. H can also fall between L and I, but cannot change the
  captured integer. The same set follows. A shift in place of the outer
  addition forces the read before H and gives only 1.
* [Division on the left](../examples/order_fault_left.cpp) and
  [on the right](../examples/order_fault_right.cpp). F and G must both
  precede the division D. H throws. The prefixes H, F H, G H, F G H and
  G F H reach the handler, which returns 42 under [except.throw]/2.
  F G D and G F D reach UB by [expr.mul]/4. Neither abrupt transfer
  continues the sum. These are model prefixes after hiding inert work.
  Under [intro.abstract]/5, the possible undefined execution removes
  implementation obligations for this input. In particular 42 is the
  only **modeled normal** result, with no exclusion claim about native
  exit codes.

[OrderExamples](../Theseus/OrderExamples.lean) proves membership in
both directions for each hand-built program and two sequenced controls.
The completeness witnesses use 2,048 nodes, 160 steps and arity 5. A
separate frontend test and the CLI runs cover the path from source.

```sh
lake build theseus Theseus
scripts/check.sh
for f in examples/order_*.cpp; do .lake/build/bin/theseus --all "$f"; done
EPHYRA_SEED=20261218 EPHYRA_REGRESSIONS_DIR="$(mktemp -d)" \
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential \
  evaluation_order -- --nocapture --test-threads=1
```

The focused run checks 66 defined programs, 264 compiler executions and
ten Lean-only sets. Both compilers at both optimization levels observed 1
for the two load examples. The [coverage record](../COVERAGE.md) includes
the full campaign, proof inventory and search limits.
