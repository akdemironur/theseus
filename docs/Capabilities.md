# Verifying C++ with Theseus

The [external project tutorial](Tutorial.md) includes a two-call client,
a deliberate error at an array write and a user-defined predicate.
For the deterministic verification work, the [capability index](../verification/deterministic/matrix/capabilities.md)
connects each judgment to its proofs, controls and remaining manual inputs.
The [phase guide](../verification/deterministic/status.md) summarizes the
public results and outstanding experiments.

Start with [a new application](#a-new-application) or look up a construct in
[functions and expressions](#functions-and-expressions),
[ownership and cleanup](#ownership-and-cleanup),
[loops and verification conditions](#loops-and-verification-conditions),
[modular clients](#modular-clients) or [concurrency](#concurrency).
For a new class see [provider obligations and calls](#stateful-class-contracts).
The [transfer trials](#transfer-trials) separate the original failures,
repairs and first-pass measurements. [Reproduction and limits](#reproduction-and-limits)
covers the checks, trust boundary and search limits.

Import `Theseus.Framework` for reference rules and simple clients. Add the
indicated rule modules as needed. The proof target is the actual imported
`Program`. A tactic builds a Lean
term using the [Iris rules](Logic.md). An open theorem specifies its inputs,
memory, frame and continuation, or assumes public operations on an abstract
view. Its final link supplies the implementation and checks the translated
entry. For sequential programs, [`adequacy`](../Theseus/Logic/WP.lean)
takes a `VerifiedMain` and **any** reachable finite prefix under `Step p .all`.
Every live prefix admits a step. Every final state satisfies the specified
result. Faults are excluded. Ordinary and caught programs also exclude
termination at an exception boundary. The explicit nonthrowing tests
require the modeled termination reason instead.
An [execution witness](../Theseus/Library/Execution.lean) supplies the
existence direction of an exact result. One witness per allowed result
rules out vacuity without restricting evaluation order. General termination
would require a separate proof.

Follow the evidence only as far as each entry goes. An expression,
segment or contract with a supplied continuation establishes a local
rule. A complete client also needs the real entry, provider laws, link
and adequacy. An unsolved Lean goal shows where a proof stopped. Only
a contradiction or a counterexample establishes that a claim is false.

## A new application

Use the [external driver](Verify.md) for one header, one client translation
and one normal integer result. From a built checkout try this example in
a temporary directory. Only `import` refreshes generated files.

```sh
lake build theseus Theseus.Framework Theseus.Framework.VCMode Theseus.Library.Execution Theseus.Logic
repo="$PWD"
project=$(mktemp -d)
(
  cd "$project" || exit 1
  cp "$repo/examples/library/award.hpp" "$repo/examples/library/points.cpp" .
  cp "$repo/tests/framework/driver/"*.lean .
  "$repo/scripts/theseus-verify" import award.hpp points.cpp
  "$repo/scripts/theseus-verify" award.hpp points.cpp 42
)
```

1. Change [the public contract](../tests/framework/driver/Contract.lean)
   first. `Spec p` quantifies over all allowed inputs. For
   [`award`](../examples/library/award.hpp), `Fits n` and
   `Fits ((n + 3) * 2)` suffice for
   `cpp_ref p "award" [n ↦ n + 3] returns (n + 3) * 2`.
   To describe multiple exits or abstract state, use
   [`VC.Effects`](Conditions.md#contracts-and-effects). Specify entry
   ownership, allowed transitions, normal and exceptional facts, physical
   footprint, events, room and the exact increase in the block array.
2. Prove [`implementation`](../tests/framework/driver/Body.lean) for
   arbitrary `p` under `Header.Linked library p`. After introducing inputs,
   use `cpp_verify using link` or `cpp_enter using link`, `cpp_step` and
   `cpp_resume`. Remove the final bound to see the arithmetic obligations.
3. Put [`caller`](../tests/framework/driver/Client.lean) in a module that
   sees the translated [client](../examples/library/points.cpp) and the
   contract. Here `cpp_client` composes the public law. Keep
   [`witness`](../tests/framework/driver/Witness.lean) independent. Run
   `scripts/theseus-verify` by absolute path from the application directory.
   The default command checks import freshness, all four files, the closed
   result, dependencies, axioms and kernel replay. Run
   `bash tests/framework_driver.sh` from the checkout to repeat successful
   cases and stale, missing, wrong, unproved and forbidden-dependency checks.
4. To work on one unit, use
   `"$repo/scripts/theseus-verify" interactive Client award.hpp points.cpp`
   or `"$repo/scripts/theseus-verify" report --unit Client award.hpp points.cpp`
   in the project. A report with open goals exits 2. Only the full pipeline
   checks the complete certificate. Use the direct Lean API for multiple
   allowed outcomes, worker protocols or more general program types.

### Add a representation

Choose private resources and prove laws that expose only the operations a
client needs. In [`payload`](../Theseus/Applications/Spatial.lean) the list
representation entails a live head integer and a separating implication
that accepts **any** replacement value and reconstructs the list. The law
keeps the root, next link, tail and allocation tickets in that obligation.
Register `attribute [local cpp_resource] payload`. With proofs of the two
operand evaluations, `cpp_store_int rhs at lhs` uses this law to perform the
update under a caller frame. Compare `prefixStore` and `pointeeStore` in the
same file. Only the laws and resources change.

For a public family, describe the abstract state and what a client owns.
[`storageView` and `publicAPI`](../Theseus/Applications/QueuePublic.lean)
give the footprint, construction and destruction, transitions, returned
values and output behavior of a borrowed object. Prove `expose` from its
public `Spec`, register the `Interface` instance and keep the concrete
representation in [the provider](../Theseus/Applications/QueueAPI.lean).
For objects with different lifetime rules see the
[ledger and operation registrations](../Theseus/Applications/OwnerRegistration.lean).
Each rule needs a proof of its transition and preservation of the other
objects. The [cycle control](../tests/framework/Cycle.lean) illustrates a
registration that cannot make progress.

### Add a domain lemma

In [the erase proof](../tests/framework/ConditionsLoop.lean) start with
`cpp_range_enter target`, then `cpp_vc_run`. Supply `remaining xs` and
`xs.length` at the selected loop. Use `cpp_vc_auto` once on each generated
condition. The invariant `k ≤ xs.length` before decrement gives the index
bound after rewriting by `lengthOf`. The remaining equality of lists needs
a separate mathematical lemma `oneMore`, stating that setting element `k`
of `erased xs (k+1)` to zero gives `erased xs k`. At the respective pauses use

```lean
cpp_report "index.pure.bound"
cpp_replay "index.pure.bound" =>
  rw [lengthOf]
  omega
```

```lean
cpp_goal "next.footprint"
cpp_replay "next.footprint" => exact oneMore xs k bound
```

[Reports](Conditions.md#reporting-and-replay) include the generating rule,
available source points, premises, required fact and resources. Select a
full ID or a unique suffix. Sibling goals survive replay. The invariant
that the whole array is unchanged already fails on `[7]`.

For repeated proof paths, [the reporting tactics](../Theseus/Framework/Obligations.lean)
assign distinct goal IDs at first inspection, skipping reserved IDs.
[Two calls on one list](../tests/framework/ReplaySiblings.lean) leave
independent authorization premises from `cpp_client`. Solve the query
before the push with `cpp_replay`. The push retains its ID and source
position. Run `python3 -B tests/framework_replay_goals.py` to check both
orders, a rejected selector, reserved names and sibling preservation.
This is an open proof with explicit permissions for both calls.

## Functions and expressions

* **Machine-width integers.** The [conversion rules](../Theseus/Framework/Integral.lean)
  and [read rules](../Theseus/Framework/IntegralRead.lean) distinguish
  modular conversion from an exact result. Use [the extension](Framework.md#integer-conversions)
  on a [reference](../Theseus/Applications/AdvanceCode.lean) or a
  [method with output](../Theseus/Applications/AdjustCode.lean).
  [Links](../Theseus/Applications/ConversionLink.lean) and
  [witnesses](../Theseus/Applications/ConversionWitness.lean) remain
  separate. Run `python3 tests/framework_import.py` to check the
  [overflow, truth-value and narrowing controls](../tests/framework/IntegralControls.lean).

Run `python3 tests/framework_import.py` after `lake build theseus Theseus` for the examples
in this section. The [harness](../tests/framework_import.py) imports native
fixtures into a temporary directory, moves declarations, alters bindings,
checks failures at the changed source and runs dependency checks. Some
fixtures establish a prefix or an open action only.

| Source and required input | Proof rule and automation | Evidence and paired control |
| --- | --- | --- |
| Free function, overload, method, constructor, destructor, field or selected template. Supply an owner, type or ABI key where needed. | [Native import](HeaderImport.md) with `--declarations` and [`cpp_select%`](../Theseus/Framework/SelectionMode.lean). [`Definition.link`, `Layout.link` and `Member.link`](../Theseus/Framework/Select.lean) transport actual lookup equations. | [Queue, Stamp and Search](../tests/framework/Declarations.lean) check overloads and specializations. A changed body still selects, fails the old link and reaches 1 instead of 26. |
| Signed reference assignment, increment, branch and return. Supply input and arithmetic bounds. | `cpp_verify` applies [`Definition.refSpec`](../Theseus/Framework/Reference.lean) for canonical referents. [`Definition.write` and `Write.spec`](../Theseus/Framework/Write.lean) support arbitrary initial storage with a write on each path. | [Open increment](../Theseus/Applications/Increment.lean) and [compatibility](../tests/framework/Compatibility.lean). Missing range and wrong return survive as goals. See the [linked clients](#values-and-borrows). |
| Output parameter and receiver projections. Supply bindings, current loads and projection facts. | [`cpp_expression` and `Read.binary`](../Theseus/Framework/Expression.lean) retain both evaluation orders. `cpp_verify` uses [`Output.prove`](../Theseus/Framework/Method.lean) to discharge the method call. | [`addDelta` and `difference`](../tests/framework/Output.lean) handle different layouts. Changing the assignment leaves `n + x + 1 = n + x`. |
| Two side-effecting arguments. Supply both continuations and range facts. | [`cpp_order`, `Order.wp_call` and `Order.wp_owned`](../Theseus/Framework/Order.lean) gather arguments by formal position and preserve the independent frame. | [Two callers and four witnesses](../tests/framework/Order.lean) cover 3 or 12 and 172 or 139. A one-order postcondition fails. |
| Locals, nested blocks, early return, calls and throws. Supply callee effects and destructor laws. | `cpp_scope_enter`, `cpp_scope_step` and `cpp_scope` apply [`Body.call`, `Body.branch`, `Body.raise` and `Cleaning.done`](../Theseus/Framework/Activation.lean). | [`adjustOpen` and `adjustPaused`](../tests/framework/Activation.lean) separate an assumed increment from its proof. [Cleanup controls](../tests/framework/ConditionsCleanup.lean) require a destructor on both exits. Run `python3 -B tests/framework_conditions.py` for these. |
| Pointer member read, write and nested call. Supply direct receiver facts and framed effects. | [`cpp_fields`](../Theseus/Framework/FieldMode.lean) uses [`MemberSlot.read` and `write`](../Theseus/Framework/FieldSteps.lean). `cpp_nested_enter` and `cpp_nested_resume` apply [`Nested.call`](../Theseus/Framework/NestedCall.lean). | [Cursor and owner](../tests/framework/PointerMethods.lean) check the slot and leave a false pointer return open. The [move proof](../Theseus/Applications/OwnerMove.lean) distinguishes self-assignment. |

## Ownership and cleanup

The [indexed rules](Logic.md#indexed-storage) distinguish allocation
authority from permissions for individual cells. A cell has an address,
generation, type, phase and contents. [Lifetime rules](../Theseus/Logic/IndexedLifetime.lean)
govern replacement and retirement. [Slice rules](../Theseus/Logic/Slice.lean)
permit an end pointer but require an interior location for a load. A
cumulative slot charge includes retired blocks. To prove an object was
freed or that an iteration allocated nothing, check the lifetime or
per-step evidence in addition to the charge.

| Construct and premises | Checked proof | Evidence and replay |
| --- | --- | --- |
| Split, lend, write and rejoin under a frame. Supply a matching permission and any representation laws. | [`cpp_spatial`, `cpp_frame_step` and `cpp_store_int`](../Theseus/Framework/SpatialMode.lean) build [`Take`, `Take.rule` and `Take.action`](../Theseus/Framework/Spatial.lean). Only persistent assertions support duplication. | `lake env lean tests/framework/Spatial.lean` checks [slices, existential witnesses, illegal duplication, missing allocation authority and stale generations](../tests/framework/Spatial.lean). |
| Local construction, single-field publication and scalar `new` with two fields. Supply reservation, layout, evaluated arguments and room. | [`cpp_construct`](../Theseus/Framework/Construct.lean) checks field initialization. `cpp_publish` applies [`Destination.build`](../Theseus/Framework/Publication.lean). [`Pair.Allocation.make`](../Theseus/Framework/PairSelect.lean) checks both orders and retires parameter slots. | [Reachable Stamp prefix](../tests/framework/Construction.lean), [Slice allocation and wrong parameter schema](../tests/framework/Allocate.lean), [owner construction](../Theseus/Applications/OwnerCreate.lean). Run `python3 tests/framework_import.py`. |
| Placement replacement of a complete automatic integer, live or explicitly ended. Supply slot, binding, owner and cell. | [`cpp_vc_renew slot`](Renewal.md) uses [`renew`](../Theseus/Framework/Renewal.lean). The initializer runs during reservation. Publication advances generation even for the same value. `Published.stale` excludes the old cell. | `python3 -B fuzz/renewals.py --fixture` checks [alias replacement](../tests/framework/renew.cpp), [reachable entries](../tests/framework/RenewalEntry.lean), outcomes, stale, reserved and missing permissions. The open proof covers the selected expression. |
| Registered local objects, final observation, return or integer catch. Supply abstract object laws and teardown costs. | [`cpp_client` dispatch](../Theseus/Framework/Automatic/Mode.lean) uses [`Complete.verified`](../Theseus/Framework/Automatic/Ledger.lean), [`Run.ret` and `Run.raise`](../Theseus/Framework/Automatic/Finish.lean) and [`Destructor.cleanup`](../Theseus/Framework/Automatic/Table.lean). | [Empty ledger](../tests/framework/Reading.lean), [missing and ambiguous providers](../tests/framework/Ownership.lean) and [mixed owner client](#owners-and-exceptions). Run `python3 tests/framework_import.py` and `lake env lean tests/framework/Cycle.lean`. |
| Leave a scope or propagate an exception. Supply the pending destruction list and disposal law for each object. | [`Drain.run`, `Scopes.run` and `Scopes.action`](../Theseus/Framework/Cleanup.lean) compare actual actions and compose destructor words. | [Restoration](../Theseus/Applications/RestoreCleanup.lean) tracks the saved referent on both exits. `lake env lean tests/framework/Cleanup.lean` checks [cleanup controls](../tests/framework/Cleanup.lean). |

**Array deletion from an owner.** For a selected destructor containing
`delete[]`, supply a live record and pointer member, a nullable array
base with [`Disposable`](../Theseus/Framework/FieldSteps.lean) at its
actual length, one spare slot and a batch covering the retiring blocks.
`cpp_field_step` and [`ScalarMember.finalizer`](../Theseus/Framework/Discharge.lean)
give the physical path. [`Expired.revoke`](../Theseus/Framework/Discharge.lean)
consumes the tickets. [The generated proof](../fuzz/disposal.py) gives
`Campaign.dispose` and `retire` for arbitrary linked programs, then
`applied` for the imported one. It records one destructor entry and
expiry of the root, member and any owned array. Scalar eligibility leaves
the array premise open. `disjoint` proves incompatibility for nonnull
blocks. Null permits both policies. [The replay](../fuzz/Disposal.md)
varies normal and return exits and checks a separate main witness and
allocation trace. The universal proof covers destruction only.

**Failure before registration.** For a direct construction with an integer
reference and an integer catch, supply the destruction order, failed
receivers, restored value and result to [`cpp_unwind`](Framework.md#construction-failure-before-registration).
[`Aborted.actions` and `Retire.drain`](../Theseus/Framework/FailedMembers.lean)
check the completed prefix and propagate the same exception.
[`Verified.main` and `Verified.observed`](../Theseus/Framework/FailedScope.lean)
give the WP and observations, including the cut before the handler.
[Member failure](../examples/library/member_failure.cpp) restores 40 and
returns 42. [Body failure](../examples/library/body_failure.cpp) restores 31
and returns 24. [Child](../Theseus/Applications/AbortChild.lean) and
[body](../Theseus/Applications/AbortBody.lean) are closed source proofs.
[Witnesses](../Theseus/Applications/AbortWitness.lean) and
[exact results](../Theseus/Applications/AbortExact.lean) check existence
and exclusion of failed receivers. Run `lake build Theseus.Applications.AbortExact`
and `python3 tests/framework_import.py` for the [wrong inventory, restoration
and handler controls](../tests/framework/UnwindControls.lean).

**Nonthrowing boundaries.** Supply the live integer payload and the
expected termination reason or normal response to
[`cpp_boundary`](Framework.md#exceptions-at-a-nonthrowing-boundary).
[Paired function and constructor proofs](../Theseus/Applications/StopProof.lean)
cover both exception policies. Run `lake build Theseus.Applications.StopExact`
and `lake env lean tests/framework/StopControls.lean`.

## Loops and verification conditions

Import [`Theseus.Framework.VCMode`](../Theseus/Framework/VCMode.lean).
`cpp_vc_step` takes one step, `cpp_vc_run` repeats applicable steps and
`cpp_vc_auto` tries the available solvers on each condition. The
[reporting tactics](../Theseus/Framework/Obligations.lean) leave ordinary
Lean goals. Enable `set_option theseus.traceVC true` to record attempts.

| Source and annotation | Semantic rule | Worked proof, control and replay |
| --- | --- | --- |
| Integer assignment and abstract state change. Give a selected position and proposed successor. | `cpp_vc_store` and `cpp_vc_effect` use [`store` and `finish`](../Theseus/Framework/Conditions.lean) for ownership, permitted transition, exit, footprint, events and cost. | [Store](../tests/framework/ConditionsStore.lean) and [exceptional exits](../tests/framework/ConditionsCleanup.lean). `python3 -B tests/framework_conditions.py` tests wrong cost, absent frame and incorrect exit. |
| Nested singleton blocks that fall through in a reference function. Give input and bounds. | [`BranchVC`](../Theseus/Framework/BranchVC.lean) extends `cpp_vc_run` through [`Fallthrough.branch` and `resume`](../Theseus/Framework/BranchFrame.lean). Check both continuations with branch hypotheses. | [Nested header](../tests/framework/nested.hpp) and [selective replay](../tests/framework/BranchProof.lean). `python3 -B tests/framework_branch_vcs.py` drops a bound, changes the postcondition and shifts locations. |
| Subscript, local update, branch and pre-test loop over a borrowed buffer. Give a `Loop` with invariant, slots, locals, contents and natural rank. | `cpp_range_run` and `cpp_range_loop` use [`Runs.write` and `Runs.loop`](../Theseus/Framework/RangeRules.lean). [`Runs.annotate`](../Theseus/Framework/RangeMode.lean) also underlies `cpp_vc_loop` and `cpp_vc_next`. | [Two-pass paint](../tests/framework/Paint.lean), [wrong preservation](../tests/framework/RangeControl.lean) and [erase repair](#add-a-domain-lemma). Run `python3 tests/framework_range.py` and `python3 -B tests/framework_conditions.py`. |
| Pre-test loop with a memory-changing guard, early match or reclamation. Give a `Plan` with facts, footprint, test, move, value, rank and remaining slots. | [`cpp_vc_while`](../Theseus/Framework/WhileMode.lean) uses [`Plan.run`](../Theseus/Framework/WhileVC.lean) and [`While.account`](../Theseus/Framework/CostedWhile.lean). The last test also consumes its charge. Only continuing iterations need strict decrease. | [Iterator search](../tests/framework/WhileSearch.lean) and [node drain](../tests/framework/WhileDrain.lean). `python3 -B tests/framework_while.py` checks missing count, false preservation, unchanged rank and guard cost. See [all 16 conditions](Conditions.md#loops-with-memory-effects). |

These loop conclusions concern the selected segment under its entry
premises. The surrounding proof still has to establish entry and connect
the continuation. A `break`, `return` or throwing body needs a different
rule from this normal `while` traversal.

For `WhileSearch.scan`, supply the cursor operations, remaining suffix,
room and an ordinary continuation. The result carries the first match,
test cost and scope release. For `WhileDrain.clear`, supply a guarded
chain in its live or destroying phase and enough space for each removal.
The result is an empty chain with every original node slot retired.
[The generated pair](../fuzz/WhileVCs.md) moves both headers, links
each to a probe and checks the two independent `OutcomeOf` witnesses.
The driver requires 32 labeled conditions per pair, six discharged on
the initial solver pass. The other 26 need assistance. It removes and
replays the cursor decrease proof at the relocated increment. These
witnesses do not establish universal safety for the probe callers.

* **Callback in a counted loop.** [CountedMode](../Theseus/Framework/CountedMode.lean)
  selects the count, reference and callback. The [invariant](../tests/framework/CountedBody.lean)
  describes the updated cell after each prefix. The [open caller](../tests/framework/CountedClient.lean)
  uses only the public effect. [Link](../tests/framework/CountedLink.lean)
  and [witness](../tests/framework/CountedWitness.lean) check its provider
  and result. Run `python3 -B tests/framework_counted.py` for all three
  modules and the paired rejection tests. See the [example](Framework.md#a-counted-callback-and-a-framed-caller)
  for the slot bound and callback hypotheses.

## Modular clients

[Development clients](Clients.md) records the fixed application set
and separately lists algorithmic and assisted uses. [The source audit](FrameworkSurface.md)
shows which declarations, registrations and supporting rules each
script uses. A short invocation can depend on substantial custom work.

The [mixed inventory rules](Framework.md#combining-ownership-with-integer-locals)
frame an integer across a list update or a handle query. The
[open clients](../Theseus/Applications/Mixed/Clients.lean) use the
[local operation registrations](../Theseus/Applications/Mixed/Register.lean)
and [scalar contract](../Theseus/Framework/Automatic/ScalarMode.lean).
Check [both exit orders](../tests/framework/Deferred.lean), the
[links and safety proofs](../Theseus/Applications/Mixed/Link.lean) and
[wrong results](../tests/framework/Mixed.lean) with the commands in the guide.

Compare assumptions in the **open** modules with the proofs supplied
by the **links**. [Matched types](../tests/framework/Matched.lean),
[dependency checks](../tests/LogicDependencies.lean) and
[work accounting](FrameworkCosts.md) address different parts of that review.

### Stateful class contracts

Start with a [public model](../Theseus/Applications/Mixed/ClassModels.lean).
Give `Class.Shape` the declaration keys, initial state, owned slots
and construction and destruction charges. Give `Unary` and `Observer`
the allowed states, results and costs, with a state update for the
mutator. The [contract guide](PublicClass.md) explains the supported
default constructor, integer argument and const nullary query. These
operations complete normally with an empty event word.

* **Implement the contract.** For an arbitrary program and
  `link : Header.Linked library p`, use `cpp_enter using link` on the
  existential interface. [`Class.assemble`](../Theseus/Framework/Automatic/PublicClass.lean)
  leaves `view`, `cleanup`, `initial`, `update` and `inspect`. Supply one
  `Realization` with spatial validity and stability outside the footprint,
  then the destructor, constructor and two method laws for that same view.
  [Introduction and operation rules](../Theseus/Framework/Automatic/Composition.lean)
  require exact charges and preservation of unrelated state. For an
  existing table, [`Class.Embeds`](../Theseus/Framework/Automatic/Restriction.lean)
  transports its laws through a proved inclusion.
* **Call through the public interface.** [`fromList` and `fromOwner`](../Theseus/Applications/Mixed/ClassClients.lean)
  run `cpp_client` given only an abstract realization and applicable laws.
  [Provider adapters](../Theseus/Applications/Mixed/ClassProviders.lean)
  discharge them at [the links](../Theseus/Applications/Mixed/ClassLink.lean).
  [Separate witnesses](../Theseus/Applications/Mixed/Witness.lean)
  give exact answers 41 and 42 for [the list](../examples/library/list_value.cpp)
  and [the empty owner](../examples/library/unique_value.cpp).
  These reuse the fixed mixed callers above. Run
  `lake env lean tests/framework/PublicClass.lean` for the
  [denied insertion and wrong observation](../tests/framework/PublicClass.lean).
* **Two inventories.** Give `cpp_client` both destructor laws via
  [`Together`](../Theseus/Framework/Automatic/Together.lean) and the
  relevant method laws. [Table sums](../Theseus/Framework/Automatic/Union.lean)
  retain lexical order and disjoint ownership. Use `Together.withInt`
  for scalar locals. [The open examples](../tests/framework/Together.lean)
  reverse declaration order and check early cleanup, a wrong answer
  and ambiguous injections. Automatic lookup tries up to three nested
  injections. Run `python3 -B tests/framework_together.py` for the
  [linked list proof and exact result](../tests/framework/TogetherLink.lean.in).
  In that native unit the second table stays empty. The two-live-class
  examples here assume an entry.

### Returning and composing calls

* **Return with a live object.** `cpp_client` uses
  [`Expression.literalInt`](../Theseus/Framework/Automatic/Gate.lean)
  after checking the converted literal. For an early return in a fresh
  nested block, [`WithInt.outer`](../Theseus/Framework/Automatic/ScalarMode.lean)
  checks the nearest binding and reads its live integer fragment.
  Both preserve the inventory until cleanup. [The two generated families](../fuzz/MixedLocals.md#returning-with-a-live-object)
  vary the guard and declaration order. Older scalars survive explicit
  destructors and retire at scope expiration.
* **Return a method result from a branch.** For a block containing just
  `return x.read();`, [`Run.innerCall`](../Theseus/Framework/Automatic/Composition.lean)
  asks for a `Returning` judgment. The selected `Table.Operation` proves
  the evaluation in the fresh empty scope. Its patch updates the receiver
  and charges fresh storage. The jump pops this scope before cleanup of
  the new outer inventory. The rule accepts a direct call yielding a
  number in a normal function exit. It does not synthesize arbitrary
  statements before that return or a throwing method. See the
  [failure and replays](../transfer/round2/Returns.md).
* **Any finite call prefix on one object.** With the four public laws,
  `cpp_series storage start push test` uses [`Class.Cursor.verify`](../Theseus/Framework/Automatic/Series.lean).
  The fold checks the receiver, keys, integer range, preconditions and
  cumulative room at each statement. `resume` composes that prefix with
  a proved continuation. `finish` or `choose` accounts for the last
  observation and destructor, returning an integer or branching between
  two literals. The [generated list proof](../fuzz/MixedLocals.md#checking-arbitrary-call-prefixes)
  interleaves discarded observations with an insertion. Its additional
  open theorem `folded` earns no extra case credit.

In both modes [the driver](../fuzz/mixed_locals.py) links the ordinary
`client` proof, derives `verified`, checks independent reachability and
allocation evidence, and refutes the next integer using the witness.
Missing contracts and changed answers also exercise residual goals.
The series link uses the ordinary proof. The second proof is checked
separately at the same open type. See [focused replays](#focused-replays).

Run `python3 -B tests/framework_series.py` for
[both open `cpp_series` paths](../tests/framework/SeriesOpen.lean).
A [two-insertion list caller](../tests/framework/series_list.cpp) uses
`choose`. Its [link and prefix safety](../tests/framework/SeriesLink.lean)
use `Nodes.implementation` directly. A [Stamp variant](../tests/framework/series_stamp.cpp)
returns the integer query via `finish` under assumed operation laws.
[Controls](../tests/framework/SeriesControls.lean) check the exact last
available slot, insufficient room during the prefix or cleanup, an obsolete
key, a denied second update and a wrong answer. [Independent witnesses](../tests/framework/SeriesWitness.lean)
support [the exact list result 23 and rejection of 43 for Stamp](../tests/framework/SeriesAudit.lean.in).
The Stamp proof remains conditional on a provider.

### Values and borrows

* **Reference updates.** [The scalar caller rules](../Theseus/Framework/Client.lean)
  compose effects at call sites. The [original adapter](../Theseus/Applications/ReferenceClientAdapter.lean)
  keeps the quantified `BumpSpec`. See the [award](../Theseus/Applications/AwardClient.lean)
  and [signed](../Theseus/Applications/SignedClient.lean) callers,
  [links and adequacy](../Theseus/Applications/ClientLinks.lean),
  [direct variants](../Theseus/Applications/DirectLinks.lean) and
  [exact results](../Theseus/Applications/ClientResults.lean). Reference,
  penalty, award, dial and signed return 82, 27, 42, 15 and 20.
  [Signed reachability](../Theseus/Applications/SignedWitness.lean) rules
  out 21. Run `lake env lean tests/framework/Client.lean`.
* **Reverse.** [The provider](../Theseus/Applications/ReverseNative.lean)
  uses [`sweep`](../Theseus/Applications/Reverse.lean) and
  [the invariant](ReverseSteps.md) for a valid non-null subrange, possibly
  empty, with `3 + length / 2` private slots. [`ClientPlan.call`](../Theseus/Framework/RangeClient.lean)
  restores the frame. [Open caller](../Theseus/Applications/ReverseCaller.lean)
  → [link and prefix safety](../Theseus/Applications/ReverseCallerLink.lean)
  → [witness and exact 42](../Theseus/Applications/ReverseCallerResult.lean)
  for [reverse.cpp](../examples/library/reverse.cpp). Run
  `python3 -B fuzz/range_clients.py --fixture` for the
  [overlapping ranges](../tests/framework/range_overlap.cpp),
  [contract controls](../fuzz/RangeProofs.md) and
  [original open type](../tests/framework/RangeOpen.lean).
* **Borrowed FIFO.** [The contract](../Theseus/Library/Queue/Contract.lean)
  requires initialized storage, `0 < n ≤ 2^30` and a disjoint output.
  [The method proofs](../Theseus/Applications/QueueActions.lean) apply
  [`cpp_guard_invoke` and `cpp_guard_run`](../Theseus/Framework/GuardedMode.lean)
  to the guarded updates. [`Model.verify`](../Theseus/Framework/MethodRefinement.lean)
  relates them to the abstract transitions and indexed heap exchange.
  [The implementation](../Theseus/Applications/QueueAPI.lean) preserves
  failure behavior and returns the borrow on destruction. [`Borrowed.verify`](../Theseus/Framework/BorrowedEffects.lean)
  drives [caller A](../Theseus/Applications/QueueCallerA.lean) and
  [caller B](../Theseus/Applications/QueueCallerB.lean).
  [Links](../Theseus/Applications/QueueCallerLink.lean) and
  [exact results](../Theseus/Applications/QueueCallerResults.lean)
  give 0 and 20. [The interleaved client](../tests/framework/interleaved.cpp)
  checks two objects and a failed pop that preserves caller data. Run
  `python3 -B fuzz/borrowed_clients.py --fixture` for
  [wrong-result, missing and ambiguous contract controls](../fuzz/BorrowedClients.md).
  The [queue guide](QueueSteps.md) also covers disjoint slices in the same
  allocation.

### Owners and exceptions

* **Short-circuit calls.** [Expression.gate](../Theseus/Framework/Automatic/Gate.lean)
  composes public operation laws only along the selected path. The
  [moved handle](../tests/framework/guarded_move.cpp) and
  [conditional pop](../tests/framework/guarded_pop.cpp) each use two
  owners. Run `python3 -B tests/framework_gates.py` to check the open
  `cpp_client` proofs, links, lifetimes, witnesses and wrong answers.
  See [the rule and its premises](Framework.md#short-circuit-tests-on-live-objects).

* **Move-only ownership.** [The nine-operation provider](../Theseus/Applications/Owner.lean)
  covers release, readoption, replacement, self-move and destruction.
  See [resource transfer and discharge](UniqueSteps.md).
  [First](../Theseus/Applications/OwnerLaunchA.lean) and
  [second](../Theseus/Applications/OwnerLaunchB.lean) open callers share
  [a link](../Theseus/Applications/OwnerLaunch.lean). A third
  [interleaved caller](../Theseus/Applications/OwnerClientC.lean) tests a
  moved-from object. [Native links](../Theseus/Applications/OwnerClientLink.lean)
  and [exact results with witnesses](../Theseus/Applications/OwnerExact.lean)
  give 42, 20 and 47. Run `lake env lean tests/framework/OwnerLaunchControls.lean`.
* **Two interfaces.** [`pay`](../Theseus/Applications/Remit.lean) takes
  an entry equality, owner and observation contracts. The proof covers
  both operand orders and retires both owners before the handler runs.
  The [same source](../examples/library/payment.cpp)
  links with [literal and computed implementations](../Theseus/Applications/RemitLink.lean).
  [Separate witnesses](../Theseus/Applications/RemitWitness.lean) give
  [36 for both](../Theseus/Applications/RemitExact.lean).
  Run `python3 tests/framework_import.py` for the
  [wrong handler answer](../tests/framework/MixedControls.lean).
* **Linked lists.** [`Nodes.implementation`](../Theseus/Applications/ChainAPI.lean)
  uses [per-step stability](../Theseus/Applications/ChainTurn.lean)
  for identity-preserving reversal and [reclamation](../Theseus/Applications/ChainClear.lean)
  for clearing. [Two lists](../Theseus/Applications/ChainCallerOpen.lean)
  and [interleaved output and early exit](../Theseus/Applications/ChainCallerSample.lean)
  use [registered operations](../Theseus/Applications/ChainCallerRegister.lean).
  [Links and safety](../Theseus/Applications/ChainCallerNative.lean)
  and [exact results](../Theseus/Applications/ChainCallerExact.lean) give
  42 and 17. Run `lake env lean tests/framework/Chain.lean` and
  `python3 tests/framework_import.py` for [overlap and wrong answer](../tests/framework/ListControls.lean).
* **Restoring a guard.** [Construction and destruction](../Theseus/Applications/RestoreLifecycle.lean)
  plus an increment establish [the attempt contract](../Theseus/Applications/RestoreActivatedLink.lean)
  under its [caller layout](LogicRestore.md). [Open caller](../Theseus/Applications/RestoreOpen.lean)
  → [launch link](../Theseus/Applications/RestoreNative.lean). The
  [other caller](../Theseus/Applications/RecoverOpen.lean) admits all
  six argument orders and [checks restoration in the handler](Framework.md#checking-restored-state-in-a-handler).
  [The links and event proofs](../Theseus/Applications/RestoreResults.lean)
  give one destructor entry. [Both pairs of witnesses](../Theseus/Applications/RestoreExact.lean)
  give 79 or 83, and 38 or 193. Run `python3 tests/framework_import.py`
  for [rejected postconditions](../tests/framework/RestoreControls.lean).

### Growth and generic algorithms

* **MiniVector.** [The assisted growth proof](../Theseus/Applications/Growth/Body.lean)
  and [open specialization](../Theseus/Applications/GrowthLink.lean)
  cover refusal, partial rollback and commit. [`While.prove`](../Theseus/Framework/Progress.lean)
  handles the exceptional path as well as the decreasing copy step.
  [`cpp_settle`](../Theseus/Framework/Settle.lean) takes a proved segment
  and checks the resource exchange and resumed postcondition.
  See [the retained laws,
  old borrows and charges](Growth.md). The client links still use the
  library providers. [The retry caller](../Theseus/Applications/ReusingOpen.lean)
  uses [`cpp_compose`](../Theseus/Framework/Continuation.lean) with
  [supplied operation and cleanup laws](../Theseus/Applications/Reusing.lean).
  [Link](../Theseus/Applications/ReusingLink.lean) and [witness](../Theseus/Applications/ReusingResult.lean)
  establish 42 and exclude early answers. [Two history callers](../Theseus/Applications/Series/Public.lean)
  use [paired contracts on the same state](../Theseus/Applications/Series/Interface.lean).
  [Links](../Theseus/Applications/SeriesLink.lean) and
  [exact results and controls](../Theseus/Applications/SeriesResults.lean)
  give 19 and 41. Run `lake env lean tests/framework/GrowthInterface.lean`,
  `lake env lean tests/framework/Reusing.lean` and
  `lake env lean tests/framework/HistoryClient.lean`.
  [HistoryClients](HistoryClients.md) explains the observed failure and reuse.
* **First match.** [Generic traversal](../Theseus/Applications/Seek/Body.lean)
  needs [iterator operations and layout](Search.md) for a selected
  [template instance](../Theseus/Applications/Seek/Implementation.lean).
  [`Aggregate.close`](../Theseus/Framework/Callers.lean) supports
  [pointer, cursor and guarded callers](../Theseus/Applications/SeekClient/Public.lean).
  [Links and safety](../Theseus/Applications/SeekLink.lean)
  and [witnesses and controls](../Theseus/Applications/SeekResults.lean)
  give 1, 2 and 0. Run `lake env lean tests/framework/SearchBody.lean`
  and `lake env lean tests/framework/SearchClient.lean` for
  [specialization and result obligations](../tests/framework/SearchClient.lean).
  The [relocated provider](../Theseus/Applications/Seek/ImplementationAt.lean)
  accepts new source locations, with a proof for each imported definition.
  Run `python3 -B tests/framework_search_sites.py` to exercise the shifted
  header and the changed-operator control.
* **Pinned circular buffer.** [The upstream API](Ring.md) and a recovery
  law supply the [application rules](../Theseus/Applications/CircularMode.lean).
  [Window](../Theseus/Applications/CircularWindow.lean) and
  [weighted traversal](../Theseus/Applications/CircularWeighted.lean)
  reuse the existing implementation. The latter also requires a method
  fact and [loop laws](../Theseus/Applications/CircularLoops.lean).
  [Links](../Theseus/Applications/CircularLink.lean) and
  [witnesses and controls](../Theseus/Applications/CircularResults.lean)
  give 20 and 50. Run `lake env lean tests/framework/CircularOpen.lean`
  and `python3 -B fuzz/circular_clients.py --fixture`.
  [Refill](../tests/framework/refill.cpp) returns 14 and
  [excludes the wrong full-buffer policy](../fuzz/Circular.md).

The [source and library index](LibraryVerification.md) maps each original
header, client, translation and witness. It includes the retained
[dynamic allocation](DynamicStorage.md), [array rollback](../Theseus/Library/Dynamic/RollbackResults.lean)
and [reference-array](../Theseus/Library/RefArray/Results.lean) proofs.
Run `python3 tests/dynamic.py` and `python3 tests/ref_array_import.py` for
the corresponding native fixtures.

The [open observer proofs](../Theseus/Applications/Slots/Body.lean) and
[selected reference-array methods](../Theseus/Applications/Slots/Selected.lean)
exercise the same site projection as Search. They preserve slot and referent
identity, even when multiple slots designate the same live object. The
[compatibility check](../tests/framework/Slots.lean) proves equivalence with
the original three method laws. See [the moved-header test](Framework.md#reference-array-observers)
for the reduced scope, exact assumptions and two rejection controls.

## Concurrency

The [thread machine](ThreadMachine.md) quantifies over admitted finite
schedules with two workers. The specified external start, lock, unlock and
join operations succeed. The correspondence to native synchronization
routines is assumed. An enabled transition need not schedule a particular
worker. Neither fairness nor termination follows.

* **Guarded integer.** Supply the [ABI and operation](Scoped.md#supplying-a-contract-and-an-abi).
  [`cpp_workers%` and `Checked.prove`](../Theseus/Framework/Scheduled.lean)
  check main, workers, guard lifecycle and primitive identities.
  [`Invocation.run`](../Theseus/Framework/Critical.lean) transfers exclusive
  access to the shared integer. Main retains the allocation ticket. The
  worker-local Iris assertion is empty. `cpp_client` handles the
  [Cell caller](../Theseus/Applications/CellClient.lean) under the
  [saturating increment law](../Theseus/Applications/CellImplementation.lean)
  and the [Stride caller](../Theseus/Applications/StrideClient.lean)
  under the [guarded addition law](../Theseus/Applications/StrideImplementation.lean).
  [Cell](../Theseus/Applications/CellNativeLink.lean) and
  [Stride](../Theseus/Applications/StrideLink.lean) use
  [`Checked.guarantees`](../Theseus/Framework/ParallelResult.lean).
  [Safety](../Theseus/Applications/WorkerSafety.lean) includes race freedom,
  prefix progress, complete release sequences `[1,2]` and `[9,11,13]`
  after the joins, and retirement on termination.
  [Overlapping schedules](../Theseus/Applications/ScopedWitness.lean)
  establish both first workers. [Exact results and controls](../Theseus/Applications/ScopedResults.lean)
  give 2 and 13. Run `lake env lean tests/framework/Scoped.lean` for
  [wrong ABI, shadowing and contract controls](../tests/framework/Scoped.lean),
  then `lake env lean tests/framework/ScopedInterface.lean`.
* **Shared FIFO.** [Each worker](../examples/library/parallel.cpp)
  retains [its own output](../Theseus/Library/Concurrent/FifoMethod.lean).
  [`FIFO.verify`](../Theseus/Library/Concurrent/FifoClient.lean) needs a
  checked entry, valid calls, room and a certified provider. The
  [new queue link](../Theseus/Applications/QueueParallel.lean) supplies
  [`certified`](../Theseus/Applications/QueueAPI.lean) and derives
  concurrent adequacy, race freedom, [prefix refinement](../Theseus/Library/Concurrent/FifoRefinement.lean)
  and cleanup on termination. [Independent histories](../Theseus/Library/Concurrent/FifoWitness.lean)
  yield [both 0 and 1](../Theseus/Applications/QueueResults.lean).
  Run `lake env lean tests/ConcurrentFIFO.lean`. The opt-in
  [generated callers](../fuzz/FifoClients.md) also exercise
  [contract-only dispatch](../fuzz/FifoUse.lean), aliased-output
  rejection and witnessed exclusions.

## Transfer trials

These are self-authored applications selected after each engine freeze.
The authors knew the development corpus and all earlier trials. [The evaluator](FrameworkEvaluation.md) separates
an open caller from complete first-attempt credit. The latter needs the
implementation, client, link, safety proof, independent witness and
paired control. Rechecks and assistance cannot recover that credit.

### Original v1 results

The [v1 snapshot](FrameworkSnapshots.md#first-snapshot) precedes [the first selection](../transfer/round1/README.md).
Seven fixed programs and 32 generated ones cover the three interfaces
below and [a redemption caller using two of them](../transfer/round1/paired/redeem.cpp).
The [original plan](../transfer/round1/attempt.py) tries
`cpp_verify using link` for each provider and `cpp_client` in a separate
module. The link must supply the same realization for every operation,
then use `Complete.verified`. Safety requires `NormalResult`.
The independent checks are `OutcomeOf` and rejection of the next integer.

[The published results](../transfer/round1/InitialResults.md) record
**0 of 39 complete cases**, 17 open caller successes and 20 intended
rejections. All 48 provider attempts failed across three distinct
claims. Every link and safety check was blocked. All 39 execution
witnesses passed, as did fixed runs, complete coalesced exploration,
allocation checks and 156 native observations. None supplies a missing
provider proof. See [first-run commands](../transfer/round1/FirstPass.md#commands-for-the-first-run)
and [reproduction](../transfer/round1/InitialResults.md#reproduction)
for all 369 groups, the three reduced failures and a separate synthetic
wrong-target reduction on the historical engine.

The [second engine](FrameworkSnapshots.md#second-snapshot) exposes the five provider
obligations, handles both [return forms](#returning-and-composing-calls)
and supports independent replay of colliding goal paths. Three other
failures concerned unused public parameters. The assisted caller template
marks every method binder as potentially unused and keeps every premise.
The [assisted plan](../transfer/round1/Assistance.md) also charges the
representation, implementation proofs and shared pointer laws in full.

| Source policy and callers | Interactive implementation and arbitrary admitted call prefixes |
| --- | --- |
| [Two inline cells, ties preserve both](../transfer/round1/record/spec.md). [Tie and decline](../transfer/round1/record/record_a.cpp) and [two histories](../transfer/round1/record/record_b.cpp). | [`recordProvider` and `recordHistory`](../transfer/round1/assisted/record/RecordBody.lean) package array publication, mutation, observation and retirement. |
| [Two dynamic identities with ordered eviction](../transfer/round1/lag/spec.md). [Short window](../transfer/round1/lag/lag_a.cpp) and [repeated payloads](../transfer/round1/lag/lag_b.cpp). | [`lagProvider` and `lagHistory`](../transfer/round1/assisted/lag/LagBody.lean) track the retained allocation through a role change and release survivors on destruction. |
| [Positive replacement, cancellation at zero, rejection below zero](../transfer/round1/ticket/spec.md). [Recovery](../transfer/round1/ticket/ticket_a.cpp) and [replacement under a frame](../transfer/round1/ticket/ticket_b.cpp). | [`ticketProvider` and `ticketHistory`](../transfer/round1/assisted/ticket/TicketBody.lean) track acquisition before retirement, transfer from the local pointer and final release. |

Each history uses `Cursor.resume` with a checked fold and a proved suffix.
The append-only slot bound includes retired blocks. Dynamic allocation
requires the successful allocation profile. For the original selection,
the [development recheck](../transfer/round1/Recheck.md) of unchanged
proofs on v2 closed 36 of 39 open callers and matched all 39 controls.
All 48 provider groups still had obligations. No unchanged proof linked.
The [assisted development run](../transfer/round1/Assistance.md#development-result)
completed all 39 programs and all 906 groups. The 33 distinct provider
files cost 3,259 lines and 46,811 tokens. This work includes manual
implementation proofs. The [clean procedure](FrameworkAcceptance.md#rechecking-the-first-selection)
rechecks both plans on the third engine.
[Attribution checks](../transfer/round1/Assistance.md#checking-assistance)
keep the original ledger, exact caller edits and helper charges visible.

### Second selection

The [v2 freeze](FrameworkSnapshots.md#second-snapshot) precedes [BandLatch, Echo, Deposit
and Pricing](../transfer/round2/README.md). Their policies, independent
predictions, fixed callers and generated draws are frozen. [The first
attempt plan](../transfer/round2/FirstPass.md) specifies 39 programs and
908 groups. It charges provider proofs as interactive from the outset.
The open callers use only `cpp_client`. On the
[first pass](../transfer/round2/InitialResults.md), 36 open callers
passed. Ten linked automatically, all for Deposit. This misses the
two-implementation transfer target. The report distinguishes helper
elaboration failures from the three nested return obligations.

The [return rule and its controls](../transfer/round2/Returns.md) also
apply to a different interface. Rechecking the original plans closed all
39 open callers. The unchanged provider failures still blocked 29 links.
[Three corrected helper proofs](../transfer/round2/Assistance.md) allowed
all 39 cases to finish with assistance. See the implementation and history
proofs for [BandLatch](../transfer/round2/providers/array/ArrayBody.lean),
[Echo](../transfer/round2/providers/dynamic/DynamicBody.lean) and
[Deposit](../transfer/round2/providers/lifetime/LifetimeBody.lean).
The [additional paired cases](../transfer/round2/PairedClients.md)
exercise early returns on different generated inputs.

### Third selection

The [v3 snapshot](FrameworkSnapshots.md#third-snapshot) preceded the
[third selection](../transfer/round3/README.md). Each library has two
independent fixed callers and eight generated cases. Nine other callers
combine PairFold and Interlock. The [proof plan](../transfer/round3/FirstPass.md)
charges all implementation proofs as interactive. Its 39 caller modules
use only `cpp_client` after stating the target over public laws.

| Public interface and boundary | Implementation and history proof |
| --- | --- |
| [PairFold](../transfer/round3/array/spec.md) can close a partial pair. | [ArrayBody](../transfer/round3/providers/array/ArrayBody.lean) |
| [Gauge](../transfer/round3/dynamic/spec.md) can replace either of two separate holdings. | [DynamicBody](../transfer/round3/providers/dynamic/DynamicBody.lean) |
| [Interlock](../transfer/round3/lifetime/spec.md) retires both claims on conflict. | [LifetimeBody](../transfer/round3/providers/lifetime/LifetimeBody.lean) |

[All 39 first attempts linked](../transfer/round3/InitialResults.md),
including [the combined application](../transfer/round3/paired/aggregate.cpp).
All three implementations met the automatic client criterion. No body
earned automatic credit. The caller invocations cost 156 tokens together.
The providers cost 53,254 tokens after charging identical files once.
These are bounded examples with explicit exclusive ownership and successful
allocations. The [history audit](FrameworkHistoryAudit.md) checks the
general result for admitted prefixes under space and entry premises,
then checks actual use of the public laws in all 117 callers.

## Reproduction and limits

Use the [snapshot command](FrameworkSnapshots.md#reproduce-the-boundary)
in each pinned engine export with its own snapshot. The
[clean reproduction driver](FrameworkAcceptance.md) separates launch,
historical and current builds, matched trials, reports and kernel replays.
Use both unrestricted commands and inspect the resulting ledger.
A successful prefix covers only its listed stages.

Run the focused commands from the root with the pinned toolchain and a
current `lake build`. [The deterministic suite](../scripts/check.sh)
orders the prerequisites, native freshness checks, compatibility tests
and audits. Use `bash scripts/check.sh`. For a separate review run

```sh
lake env lean tests/framework/Matched.lean
lake env lean tests/LogicDependencies.lean
lake env lean tests/Audit.lean | python3 scripts/audit.py
```

* **Trust.** [The audit](LogicAudit.md#trust-boundary) checks the permitted
  axioms `propext`, `Classical.choice` and `Quot.sound`. [Dependency checks](LogicAudit.md#negative-controls-and-dependency-isolation)
  follow types and proof bodies including opaque and private helpers.
  Use [fresh kernel replay](LogicAudit.md#fresh-kernel-replay) for
  `tests.Audit` and its imports. Check temporary generated proofs separately.
  Clang, translation and name mapping remain trusted for source
  correspondence. Freshness detects edits. Spatial agreement holds at
  rule boundaries. Per-instruction preservation requires its own proof.
* **Scope.** Consult the [frontend](Frontend.md), [lifetime](Lifetime.md)
  and [memory](Memory.md) profiles. Selections may succeed where no
  automatic body rule applies. The rules here do not infer arbitrary
  loop invariants, prove allocator success outside modeled bounds, handle
  arbitrary throwing destructors or establish arbitrary ISO C++ behavior.
  For placement, only literal and omitted initialization are automatic.
  Other supported initializers need a proof that reserved memory is
  unchanged.
* **Search.** Spatial matching bounds recursive depth at 128 and registered
  transformations at eight along a path. The automatic object ledger
  rejects cyclic operation prerequisites and limits its work loop to
  100,000 iterations. Arithmetic automation can leave range, alias or
  nonlinear obligations. The [external driver](Verify.md) defaults to
  25 million heartbeats per command and 240 seconds per stage. Timeout,
  unsupported syntax and an unresolved proof are distinct from a proved
  contradiction.
* **Measurement.** Use the [launch inventory](FrameworkInventory.md),
  [comparison protocol](FrameworkProtocol.md), [proof measurements](FrameworkMeasurement.md),
  [handwritten and shared costs](FrameworkCosts.md), [stress tests](Stress.md)
  and [their development results](StressResults.md).
  Keep first attempts, annotations, supplied laws, assisted completions,
  replay and timing separate. A condition discharged automatically is
  only one step of a proof. The [development comparison](FrameworkCosts.md#search-after-removing-fixed-source-locations)
  reports median mechanical token reductions of 58.29% for bodies and
  26.60% for callers. The body median cleared the 50% target and the
  caller median missed 80%. Including the matched mathematical input gives
  reductions of 51.83% and 25.37%. The separate whole-module comparison
  gave 47.06% and 23.64%. See the [emitter inventory](FrameworkEmitters.md)
  for the separate cost of generating comparison proofs.

The [selected clients](../fuzz/SelectedClients.md), [Guard](../fuzz/GuardComparison.md)
and [FIFO](../fuzz/FifoClients.md) guides describe the comparison proofs.
The [replay procedure](GeneratedReplay.md) explains how to check independent
generated roots with conflicting module names. The [acceptance checks](FrameworkAcceptance.md#what-the-stages-check)
cover 21 fixed tasks with 27 targets per arm, 309 frozen inputs on each
arm and 96 additional framework draws. The [extension checks](FrameworkAcceptance.md#additional-capability-checks)
have separate denominators. [The D1 comparison](../DISAGREEMENTS.md)
retains the native discrepancy and requires the full modeled outcome set.

### Focused replays

[Ephyra](Ephyra.md) runs on explicit request. The following opt-in commands
select recorded points. Both mixed modes also include their two fixed
edges. Keep the printed evidence directories. See [the proof campaigns](../fuzz/README.md)
for other shapes and seeds.

```sh
cargo build --locked --manifest-path fuzz/Cargo.toml --example proofs
export CXX=g++ CLANGXX=clang++-22 LEAN_NUM_THREADS=1
python3 -B fuzz/range_clients.py --frozen --point 20261218:0
python3 -B fuzz/search_launch.py --frozen --point 20261218:0
python3 -B fuzz/fifo_launch.py --frozen --point 20261218:0
EPHYRA_REPLAY=71026803:0 EPHYRA_TESTS=0 python3 -B fuzz/mixed_locals.py --returns --boundaries
EPHYRA_REPLAY=71026803:0 EPHYRA_TESTS=0 python3 -B fuzz/mixed_locals.py --series --boundaries
EPHYRA_REPLAY=84025101:0 EPHYRA_TESTS=0 python3 -B fuzz/while_vcs.py
EPHYRA_REPLAY=84025201:1 EPHYRA_TESTS=0 python3 -B fuzz/disposal.py
```

Compare native samples by membership and complete bounded searches by
set equality. Record cutoffs separately. A generated Lean theorem has
exactly its stated domain. Observed samples, coverage and successful
replays do not extend that domain.
