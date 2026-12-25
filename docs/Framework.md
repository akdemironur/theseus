# Proving properties of imported source

See the [capability index](Capabilities.md) for a map of the public rules, examples, assumptions and checks.
The [proof surface audit](FrameworkSurface.md) traces public commands to their registered rules and supporting proofs.

Build with `lake build theseus Theseus`. Import a header using the native command.
The first invocation writes the generated module. The second checks it
without changing the file.

```sh
work=$(mktemp -d)
export LEAN_PATH="$work"
bin=.lake/build/bin/theseus
"$bin" import examples/library/award.hpp "$work/Award.lean" --name Demo.library --library --declarations --write
"$bin" import examples/library/award.hpp "$work/Award.lean" --name Demo.library --library --declarations
lake env lean --root "$work" -o "$work/Award.olean" "$work/Award.lean"
```

Save the following as `$work/Proof.lean` and run
`lake env lean "$work/Proof.lean"`.

```lean
import Award
import Theseus.Framework
open Theseus Theseus.Framework Theseus.Logic

def bonus := cpp_select% (select Demo.library_declarations (.free "award") "int (int &)")
#check bonus.found
example : bonus.signature = ⟨[(.int, true)], .int, false, false⟩ := rfl

example {p : Program} (link : Header.Linked Demo.library p) (n : Int)
    (input : Fits n) (bound : Fits ((n+3)*2)) :
    cpp_ref p "award" [n ↦ n+3] returns (n+3)*2 := by
  cpp_verify using link
```

The two integer assumptions bound the input and final computation. The
proof derives the intermediate bound. Try removing `bound`. The pending
write and return checks carry the C++ sites as Lean case names. Start with
`cpp_enter using link` to see the body in the original program. Use
`cpp_step` to apply one statement rule, prove an outstanding premise,
then `cpp_resume`. See [a checked pause](../tests/LogicInterface.lean),
[a two-way branch](../Theseus/Applications/Penalty.lean) and
[the linked rule](../Theseus/Applications/Award.lean).

### Integer conversions

Import `Theseus.Framework.IntegralMode` to extend `cpp_step`, `cpp_resume`
and `cpp_verify` on expression reads. The rules use the embedded cast kind,
target type and binary evaluation plan from the native import. The modeled
ABI assigns 32 bits to `int` and `unsigned`, and 64 to `long` and
`unsigned long`. `Integral.Width.modeled` checks the modulus against that
ABI. Conversion to an integer has an exact mathematical result
`Width.image`. By `Width.exact`, claiming a particular result requires
both representability and congruence modulo the target modulus.
`Width.id_iff` characterizes value-preserving conversions.
`Integral.toBool` separately proves the zero test.

For arithmetic, `Width.Safe` records the signed range obligation.
`Width.arithmetic_ok` proves the value with unsigned wrap where applicable,
and `Width.overflow` proves the modeled signed overflow fault outside that
range. `cpp_cast_range` is available as a separate tactic for the resulting
integer goals. The rules support ordinary read expressions with
`+`, `-` and `*` in scalar and receiver contexts. Each binary step
requires the existing ordinary-plan premises and proves both operand
orders. General `Width.integralCast` also transports a supplied evaluation
through a cast while preserving its actual output memory. These rules do
not infer a new ABI, flatten interleaved effects or cover floating point,
enumerations, bit fields or division.

See `Theseus/Applications/AdvanceCode.lean` for a wrapping increment over
all representable `int` inputs and `AdjustCode.lean` for a const member
updating a reference via unsigned 64-bit subtraction, signed narrowing and
a Boolean result. Each body requires only its header. The executable
imports enter at `ConversionLink`. `ConversionWitness` checks individual
executions independently. `tests/framework/IntegralControls.lean` shows the
source locations and residual `Fits (x + 1)` goals produced by an
overstrong claim and a successful stepped proof under a sufficient bound.

After building these modules and the native CLI, the opt-in command
`EPHYRA_REPLAY=6042221:0 EPHYRA_SEED=6042223 EPHYRA_TESTS=1 python3 fuzz/integral_casts.py --boundaries`
generates both kinds of program from each stride. It checks native results,
the model search, independent normal-execution witnesses, open body proofs,
links and dependency audits. The first line gives the artifact directory.

On two development bodies the extension replaced four residual
expression reads with two `cpp_verify` calls. The tactics and declared
contracts were unchanged between attempts. In single-worker measurements
on the development modules, the reference body took 0.83 seconds before
and 1.34 seconds after adding the rules. Its compiled proof occupied
227,616 bytes. The method took 0.78 and 2.75 seconds and produced 576,536
bytes. The faster initial attempts left two goals each. These cases use
new inputs outside the matched launch cost comparison.

## Choosing an import

Start with `Theseus.Framework` for scalar calls. Import the family that
owns a specialized rule or an extension to `cpp_client`. The table lists
module suffixes under `Theseus.Framework`. Existing rule namespaces stay
the same. For example, both `Aggregate.Interface` and `Companion.Interface`
are available from `Theseus.Framework.Callers`.

| Import now | Earlier imports covered |
| --- | --- |
| `Automatic.Composition` | `Automatic.Nested` |
| `Automatic.Deferred` | `Automatic.Scalar` |
| `Automatic.Finish` | `Automatic.Early` |
| `Automatic.Ledger` | `Automatic.Edit` |
| `Automatic.Table` | `Automatic.Sequence`, `Automatic.Drops` |
| `BorrowedEffects` | `BorrowedStart`, `BorrowedBirth` |
| `BorrowedMode` | `BorrowedCalls` |
| `BorrowedState` | `BorrowedMove` |
| `BorrowedSweep` | `BorrowedExit` |
| `Callers` | `AggregateClient`, `AggregateMode`, `Companion`, `CompanionMode` |
| `CountedMode` | `Counted` |
| `Dialogue` | `DialogueTests` |
| `Discharge` | `Expired` |
| `FailedScope` | `FailedCtor`, `FailedDispose` |
| `FieldSteps` | `MemberSlot`, `MethodBody`, `Disposal` |
| `NestedCall` | `InMethod`, `RootComparison` |
| `OrderedRefMode` | `OrderedRef` |
| `PairSelect` | `PairStorage`, `PairLaunch`, `PairFields`, `PairTransfer` |
| `Publication` | `Destination`, `Placement` |
| `SilentMethod` | `LastPointer`, `StableLoop` |
| `TransportBody` | `TransportRegion` |

Use `cpp_client`, `cpp_verify`, `cpp_unwind` or the documented step commands
to drive a proof. Internal search steps are local to their implementation.
To extend lexical cleanup, prove `Table.Dispose` for the chosen exit order
and supply the empty-list case to `Table.cleanupWith`. The adapter opens the
ledger, recovers separation and the order hypothesis, and returns the exact
remaining resources. See [the rule](../Theseus/Framework/Automatic/Table.lean)
and [the scalar policy](../Theseus/Framework/Automatic/ScalarMode.lean).

## What gets checked

* `--declarations` is optional for `--library` and `--link HEADER`. It adds
  an indexed table of the same Clang declaration rows used for the existing
  digest. The imported program, full type spellings, identifiers, locations,
  source bytes, transitive dependencies, compiler options and selector file
  remain subject to the native [header checks](HeaderImport.md).
  The ordinary format is unchanged. Changing mode also requires a refresh.
* `select` handles free functions, methods, constructors and destructors.
  Supply the owner as the modeled qualified record name including any
  specialization. An omitted type must give a unique match. Ambiguities
  report types and ABI keys. A final optional key distinguishes identical
  type spellings. Use `definition` for direct key lookup on any program.
  `layout`, `field` and `Layout.member` establish record, position and
  actual field lookup facts. `Definition.check` verifies the modeled
  signature, including reference flags, synthetic receiver, result,
  nonthrowing and constant-function flags. Source cv qualifiers and
  modeled constant-function flags are distinct.
* Success carries an actual lookup equation. `Definition.link`,
  `Layout.link` and `Member.link` transport these facts under
  `Header.Linked`, with the original bodies and field order intact.
  The label-to-C++ correspondence still relies on Clang and the frontend.
  A handmade table can mislabel a key. It cannot prove an absent lookup
  or establish an implementation contract. Require a fresh native check
  at the source boundary.
* The current `cpp_ref` tactic handles direct signed integer reference
  updates in the existing canonical reference rule, including simple
  conditions, assignment, increment and return. It obtains the ABI key
  from the contract, then unifies the actual translated function with
  the entry rule. Each step applies an existing sound rule to the current
  term. Unresolved goals or an unsupported shape give no proof. The
  selection API covers more constructs than this tactic.

[Selector tests](../tests/framework/Declarations.lean) cover a queue
output reference, an overloaded class in a separate namespace, its
constructor and destructor, and selected template arguments. Run
`python3 tests/framework_import.py` to reproduce generation, shifted
source, shadowing, ambiguity, stale-file and changed-behavior checks.
The changed fixture has a reachable return of 1 which contradicts the
old contract of 26. Its witness proves reachability only.

See also [the source analysis](FrameworkSource.md),
[the frozen comparison](FrameworkProtocol.md),
[the launch inventory](FrameworkInventory.md) and
[the measurement guide](FrameworkMeasurement.md).

## Writing through a reference with arbitrary initial storage

`Write p name n z r` proves a normal update through the reference,
for every live scalar satisfying `HasInt`. It quantifies over continuation,
stack, address, block and caller memory. The return is `r` and the exact
updated store contains `z`. The old value may come from a fill value
or from the cells map. Even storing the same value can change the map.
`Write.spec` turns this result into the original Iris call judgment with
a consumed and restored point at the same address and generation.
The rule requires one write along each path. For a branch with no write,
an unchanged store is a different obligation.

[Increment](../Theseus/Applications/Increment.lean) and
[Prefix](../Theseus/Applications/Prefix.lean) both use a single
`cpp_verify`. The [adapter](../Theseus/Applications/IncrementAdapter.lean)
supplies the launch types `Bump reference` and `Bump p → BumpSpec p`.
The [link](../Theseus/Applications/IncrementLink.lean) holds the original
open caller fixed. It proves `VerifiedMain` with result 82 and excludes
termination through the unexpected-termination exit. None of these proofs
import the old implementations. Only the link imports the caller.
The adapter is application work and the old caller gets no new proof
credit. The exact outcome still needs a separate reachability witness.

Pause with `cpp_enter` to see `WriteBody` at entry. On an assignment,
`cpp_step` generates the expression premises and a `WriteReturn` goal
for the remaining statements, whose current input is the stored value.
This return rule checks the store claim and the value read by the return
expression without assuming the update occurred at entry. For a prefix
increment inside the return statement the expression performs both
operations. Arithmetic bounds are explicit in both cases. Run
`python3 tests/framework_import.py` for checked native equivalents of the
two programs and two failing claims. Run `python3 tests/framework_audit.py`
for controls that hide a previous implementation in an opaque declaration,
a private theorem type or an unused import.

For nested scalar conditionals, `cpp_step` can also enter a singleton
block whose statement falls through to a common suffix. The rule proves
the statement from the entered slot, checks scope exit, then resumes the
suffix with the resulting value. It requires an update or another such
conditional on each path. The [nested example](../tests/framework/Nested.lean)
exercises both tests with an arbitrary starting value. A branch with a
local requiring cleanup needs a rule for its lifetime.

## Verifying a client against the contract

A scalar client can start with a `RefSpec` in its local context, or with
one transparent definition of a contract quantified over inputs. The
implementation module need not be available. This example uses the
[award contract](../Theseus/Library/Tutorial/Contract.lean).

```lean
import Theseus.Framework.Client
import Theseus.Library.Tutorial.Contract
import Theseus.Library.Tutorial.Program
open Theseus.Logic Theseus.Library.Tutorial

example (spec : Spec program) :
    VerifiedMain program (· = 42) (fun _ => False) := by
  cpp_client
```

The tactic matches the translated call key, program and reference value
against hypotheses. It applies the contract only after proving the
binding and liveness conditions of the public call rule. Unsolved
preconditions stay in Lean. An absent or ambiguous contract gives an
error at the call. `cpp_client_call` handles one call, and
`cpp_client_run` continues a main proof. The [controls](../tests/framework/Client.lean)
include a domain fact supplied after automation and the same fact proved
at a suspended call.

Supported cases have literal initializers, including negative signed
integers, direct calls on one integer reference with a local result,
and a return using the scalar read rules. Repeated calls can update the
same variable. The first call can frame one separate scalar. The tactic
currently expects a single exact integer answer. General loops, exceptional
control flow and arbitrary frames require additional rules.

[Links](../Theseus/Applications/ClientLinks.lean) close the assumptions
and use adequacy to prove progress or the expected normal result at every
finite prefix. [Results](../Theseus/Applications/ClientResults.lean)
combine them with independent existence proofs. The new signed example
returns 20, so the expectation of 21 is also refuted. These are partial
correctness and reachability results. They do not prove termination of
every run.

The [first reference pilot](../Theseus/Applications/ReferenceClientAdapter.lean)
used a handwritten quantifier adapter. The [direct proof](../Theseus/Applications/ReferenceDirect.lean)
uses the launch contract unchanged.

```lean
theorem referenceDirect (spec : BumpSpec reference) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client
```

The matcher accepts `RefEffect p key n z` or a proposition returning the
underlying `Call` after quantification. It abstracts the seven machine and
ghost arguments again and checks the resulting proof against the full
effect. The effect requires returning the new value, retaining the same
generation and updating exactly the specified cell. A stronger contextual
precondition stays universally quantified. See the [controls](../tests/framework/Effect.lean)
for an example. [Dial](../Theseus/Applications/DialDirect.lean) uses the
same rule twice. [Signed](../Theseus/Applications/SignedDirect.lean)
keeps a separate scalar. [Their links](../Theseus/Applications/DirectLinks.lean)
use the unrestricted write proofs, followed by [outcome proofs](../Theseus/Applications/DirectResults.lean).

During development the first two-call Dial
attempt exceeded 200,000 heartbeats. Checking closed arithmetic by kernel
reduction before the general equality tactic brought that case within the
default budget. Keep the failed attempt in first-attempt counts.

## Projections, argument orders and scope exits

Import `Theseus.Framework.Method` for a direct method with an output
reference. [Two header proofs](../tests/framework/Output.lean) choose
overloads and fields from the generated declarations. `Output d f c a g x n z r`
says that the projection `c` still represents `x`, the integer at `a`
and generation `g` changes from `n` to `z`, and the call returns `r`.
It is an indexed Iris `Method` with a certified operational segment.
The precondition separates the field and the output. It supplies a live
direct receiver with a bound field of the selected record. The caller
must have room for one additional block for the synthetic receiver and a
continuation satisfying `Object.Ordinary`. The resulting `Changes` proof
charges one expired slot and allows changes only to the output block.
The individual scalar update also carries a frame proof through Iris.

The two headers put the field in different positions and differ in
arithmetic and exception specification. The automatic rule covers a
reference assignment followed by a return using that reference.
`cpp_step` handles the assignment and leaves `OutputReturn` alongside
its arithmetic conditions. `Read` uses the actual argument ID and the
receiver's actual member selection. Each fact in `Provides` requires a
load at the current memory. Arithmetic retains all dispatch checks in
`Source.Ordinary` and both orders in `Eval.binary`. Supplying a different
method body with an extra increment reaches a failed store equality
after a fresh import. The deterministic test also moves the statements
and renames the locals before retrying.

The `cpp_enter` and `cpp_step` syntax kinds accept additional Lean tactic
elaborators. [Method.lean](../Theseus/Framework/Method.lean) adds handlers
for its own judgment and delegates other goals with `throwUnsupportedSyntax`.
`atStatement` tags only new premises. An extension must still construct
a proof of the incoming judgment. See the two generic direct-call modules
[Method](../Theseus/Library/Method.lean) and
[Direct](../Theseus/Library/Direct.lean) for the existing entry, exit and
field rules allowed by this extension's import barrier.

### Two side-effecting arguments

Import `Theseus.Framework.Order` for `cpp_order`.
[The tests](../tests/framework/Order.lean) cover a two-argument call
initializing a local, then an arithmetic return. One caller can return
3 or 12. The other can return 172 or 139, with different final values
of the modified local. The general `Order.wp_call` accepts a different
stack, memory and event sequence for each order. For a method it
requires the receiver first. For a free function it demands both
continuations, with `gather` recovering parameter order from either
evaluation sequence. `Order.wp_owned` carries the scalar and an independent
frame through both branches. `cpp_order_step` stops after one rule.
A concrete single-result expectation leaves a failed branch.
The four independent witnesses use bounded reduction for membership only.

### Cleanup

Import `Theseus.Framework.Cleanup`. A `Drain` exposes a list of remaining
destructions. Each step requires a `Dispose` for **every** suspended
continuation and stack. It passes the resulting memory to the next step
and concatenates their exact destructor observations. A `Scopes` proof
checks the current action list before leaving each lexical scope.
`Scopes.run` handles ordinary exit, return and propagation, and
`Scopes.action` additionally demands an Iris resource update.
`Drain.abort` handles a pending construction registration. Completed
members must still be destroyed.

[RestoreCleanup](../Theseus/Applications/RestoreCleanup.lean) starts at
the pending exit of a live guard. It retires the younger scalar, restores
the referent through the saved field and discharges the scopes on either
the return or propagation path. The proof uses the original caller
representation. It does not establish that the constructor or caller
reaches this cut. [Order controls](../tests/framework/Cleanup.lean)
start from modeled states for two live objects and an interrupted
construction. The reversed event word is contradictory. These are
open transition checks, with no reachability claim for the fixtures.
The rules here require a completing destructor. Escaping exceptions
require a separate rule for the actual context and barriers.

## Automatic objects and abstract cleanup

For a local initializer or method, state the bindings consumed and
produced, the exit, and the physical scopes on return.
[`Table.localEffect`](../Theseus/Framework/Automatic/Cut.lean) pairs
that statement with the resources owned after the operation.
[`Inclusion.transfer`](../Theseus/Framework/Automatic/Composition.lean)
transports the rule in either direction along a proved inclusion of
tables. It keeps the same machine state, continuation and cost.
An initializer consumes the empty list. A method replaces its receiver.

When returning an expression, finish the evaluation first.
[`Cleanup.returned`](../Theseus/Framework/Automatic/Finish.lean) needs
the frame and the remaining slot budget **after** evaluation. A method
can change ownership or allocate private slots before the return jump.
[`Run.innerCall`](../Theseus/Framework/Automatic/Composition.lean) specializes
`Run.innerExpression` after proving the inner scope has been retired.

With [Construct](../Theseus/Framework/Construct.lean), `cpp_construct`
proves an `Exec` judgment for an automatic record initialized by a direct
one-argument constructor. It checks reservation, argument evaluation,
dispatch, individual integer or reference fields, an empty constructor
body, the call barrier and destructor registration. The proposed
intermediate stores have no authority on their own. The proof checks
every transition, including a successful field write. An unchanged store
claim leaves registration and completion goals tagged with the source
site. [Stamp](../tests/framework/Construction.lean) checks the live
prefix from initial, including the old local and pending destructor.

[Route](../Theseus/Framework/Route.lean) supports a different use of the
same machinery. It enters a selected block and can suspend cleanup
before an opaque destructor. `cpp_preserve` proves scalar preservation
by checking each old slot against the exception address, the new store
or an inactive phase or type. [The Guard proof](../Theseus/Applications/RestoreAttempt.lean)
assumes only the construction, destruction and reference contracts.
It keeps the two argument permissions until the last step. The
[link](../Theseus/Applications/RestoreLink.lean) supplies the new proofs
of all three contracts. The result is the original `Guard.AttemptSpec`,
including its cleanup observation and the original restriction on the
caller continuation. [Compatibility checks](../tests/framework/RestoreInterface.lean)
test the old propositions in a separate module.

This is still an assisted proof. It uses the existing Guard layout,
caller model, lifetime predicates and the model lemmas `ctor_owns`,
`dtor_ready` and `restored`. The application supplies explicit
intermediate states and stack fragments, argument framing and the
composition of effects. Count these as application work. This result
covers the open body. The original proof of the caller remains separate.

## Focusing and restoring a resource

Import `Theseus.Framework.Store`. For example, a caller can pass an
arbitrary frame `F` and two adjacent slices. After an assignment at
index `k` in the first slice, the second slice has the same address,
generation and contents. The [prefix proof](../Theseus/Applications/Spatial.lean)
uses just the lookup fact `xs[k]? = some x` and the evaluations of the
two operands.

```lean
attribute [local cpp_resource] slice.focus
-- In a proof of Expression for an int assignment
  cpp_store_int rhs at lhs
```

The same tactic checks a write through a handle and an update to the
head of a chain. Each registers its own entailment. For the chain the
borrow gives one field and a wand that needs the updated field to
restore the whole representation. No node or deallocation ticket is
removed. The [tests](../tests/framework/Spatial.lean) also check
that a borrow cannot supply a deallocation ticket, a different
generation or phase, or two copies of a cell.

* `Take P Q F` means `P ⊢ Q ∗ F`. Use `cpp_spatial [h]` to solve
  it, or solve an entailment directly with an empty residual frame.
  `cpp_unpack` opens one pure or existential premise in either
  judgment. A `Take` continuation keeps the same requested resource
  and output frame. `cpp_spatial` substitutes local equalities and
  tries arithmetic. For `Take` it first tries direct matching, then
  tries different opening orders to leave unrelated packages intact.
  Each opening divides the remaining search budget among the choices,
  starting from 128. If these attempts fail, the tactic opens premises
  left to right and shows the outstanding goals. `cpp_gather` runs just
  the resource search. Use `cpp_frame_step step` on an
  indexed rule or action to inspect the inferred frame in the
  continuation. The frame must be accounted for on every exit.
* Search first matches the requested resource in the separating
  conjunction, traversing left before right. It then tries structural
  rules including duplication with a `Persistent` instance. Restoration
  wands precede explicit lemmas, which precede registered lemmas.
  Supply local laws in argument order to resolve ambiguity. A law
  must conclude an Iris entailment. Its proposition premises become
  Lean goals if they cannot be inferred. Search tracks repeated pairs
  of assertions, bounds recursion at 128 levels and permits eight
  transformations per path. It is incomplete. Try a more specific
  lemma or intermediate entailment on failure.
* Select a top-level statement using `cpp_select% (fn.position 0)`.
  `pos.atLink link` identifies it in the linked body. For
  `Statement` at that position, `cpp_step` recognizes an integer
  assignment from a local load to a variable or a subscript with a
  literal or local index. It requires lookup, load and range facts.
  A missing postcondition retains the source site. The theorem
  applies at the entry of this statement with arbitrary stack and
  continuation. Reaching that point, lifetime and cleanup of the
  enclosing scope and the caller's obligations remain separate.

## Choosing a buffer rule

* For free functions, prove argument binding once. Use
  [`Scalar.enterBound`](../Theseus/Framework/ScalarBind.lean) with the
  resulting memory, or `Scalar.invoke` for a list of scalar arguments.
  The latter checks the selected result type. `Frame.returnTo` retires
  the body and parameters, including the optional call barrier.
* For a local declaration, update or branch, use the same
  [machine rules](../Theseus/Framework/RangeRules.lean) in either
  proof style. `Frame.initialize` reserves the slot, `Frame.modify`
  checks the writable binding and `branchTo` uses the evaluated guard.
  [`Scalar.Run`](../Theseus/Framework/ScalarRead.lean) builds a finite
  execution with a fixed input. `Runs` proves an indexed weakest
  precondition and tracks ownership across writes.
* For an indexed loop, `Runs.iterate` separates the test for another
  iteration from the order used for descent. `Runs.loop` continues
  while a natural rank is positive. [`Runs.discover`](../Theseus/Framework/DiscoverLoop.lean)
  permits other well-founded ranks and can exit above the minimum.

[`LoopSyntax`](../Theseus/Framework/LoopSyntax.lean) visits both arms
of each branch for the two proposal generators. Scalar analysis keeps
source names. Mutable analysis records which writes preceded a read.
The [dependency tests](../tests/LogicDependencies.lean) check that the
execution rules work independently of this analysis.

## Updating a range in a loop

Import `Theseus.Framework.RangeMode` and open
`Theseus.Framework.Buffer`. The [public contract](../Theseus/Framework/RangeCall.lean)
takes an admissibility predicate, a slot cost and a function on lists of
integers. It quantifies over the caller, base, generation, contents and
both argument expressions. Both arguments must evaluate without changing
memory. The rule checks both argument orders. It requires a valid range,
ownership of the slice and room in the caller's append-only block table.
It returns the updated slice, restores scopes, preserves other blocks and
the backing block's metadata, and retires the new locals. The caller
can frame other owned cells in the same block.

The [native proof](../Theseus/Applications/ReverseNative.lean) starts
with `cpp_range_enter selection`. After proving the base cost and
introducing the arbitrary input, `cpp_range_run` steps straight-line
commands and leaves the first unresolved rule on each path. For the
loop it uses

```lean
  cpp_range_loop (sweep xs) ⟨0,xs.length,xs⟩
```

The annotation [sweep](../Theseus/Applications/Reverse.lean) gives
the mathematical invariant, cumulative number of slots, scalar locals
(nearest binding first), current list and natural rank. It is applied
to the actual loop reached in the proof. Initialization checks all
five components. Prove that the guard agrees with positive rank, then
use the body rule to produce a new state with smaller rank. Show the
postcondition at rank zero. The rank need not count down by one.
Here the length is at most 2147483647, the exact slot cost is
`3 + xs.length / 2` and a swap uses two reads, two writes and one
temporary. The proof uses the original mathematical list lemmas.
`cpp_range_if path` accepts a decidable path proposition and generates
both branches. `cpp_range_report` lists the current cases, hypotheses
and goals in JSON, including source positions when available.

The current rules handle direct void functions with a pointer and an
integer length, scoped scalar locals, integer addition, subtraction,
less-than, subscripting, assignments and pre-increment or decrement.
The loop rule here requires a pre-test with no separate increment
clause. The proof establishes the all-choices WP, with a decrease for
loop iterations. The linked finite-prefix result uses the existing
verified client. Reachability uses a separate witness. The
[compatibility test](../tests/framework/RangeInterface.lean) checks
the original open schema and result types. The schema proof and the
native proof are audited separately and neither imports the earlier
body proof. Both are assisted.

## Scope guards and two workers

Use the [operation contract](../Theseus/Framework/Operation.lean) for
a canonical reference to one signed integer. The operation returns
its new value. The [protected client tutorial](Scoped.md) shows how
to use `cpp_workers%` and `cpp_client` with imported wrappers, one
mutex and two successful starts and joins. It also describes the
runtime assumptions, release histories and independent witnesses.

## Entering and cleaning up a function scope

Import `Theseus.Framework.ActivationMode` for the
[activation rules](../Theseus/Framework/Activation.lean). A proof
supplies the argument gathering equality and the applicable call,
constructor and destructor contracts. For example, the
[second Guard proof](../Theseus/Applications/RestoreActivated.lean)
supplies a constructor, the reference update and one destructor
instance for each exit. A local spatial lemma reestablishes the model's
destructor precondition. The [link](../Theseus/Applications/RestoreActivatedLink.lean)
supplies the contracts after the proof has checked both paths.
The earlier assisted proof remains available for comparison.

Use `cpp_scope gathered [step n room]` to enter and run a body that
calls the given effect. An explicit `cpp_scope_enter gathered` and
`cpp_scope_step [step n room]` allow inspection after a single rule.
Use `cpp_scope_resume` on each resulting branch. The tactic tracks the
pending return or exception, preserves the event prefix through nested
calls, and retires the owned locals at the end of each scope. On a
missing or ambiguous contract the corresponding call stays unresolved.
The current automation requires concrete frame lengths for automatic
preservation checks and the supported source patterns for nested
calls, branching and cleanup.

The [second header](../tests/framework/select_max.hpp) increments a
reference, then returns the larger of the result and a floor. Its
[checks](../tests/framework/Activation.lean) give the signed bounds
and use a single caller cell. They test stepping one branch at a time,
reject absent and duplicate contracts and leave a false return
postcondition at line 8 with the taken branch condition. Run
`python3 tests/framework_import.py` after building to check the
native import, proof, controls and dependency closure together.

## Calling a range operation

Import `Theseus.Framework.RangeClientMode`. The public
[Interface](../Theseus/Framework/RangeClient.lean) maps a proposition
to a proved range contract for a specific program and function. Supply
that proposition as a local hypothesis. The [reverse instance](../Theseus/Applications/ReversePublic.lean)
converts the public specification to the framework's footprint and cost
notation. It needs no access to the body.

```lean
theorem caller (spec : Spec program "_Z7reversePii") :
    VerifiedMain program (· = 42) (fun _ => False) := by
  cpp_client
```

The tactic checks the array declaration, scalar initializers, calls,
observations, guard conditions, final expression and scope cleanup in
the imported entry. A call needs a unique applicable local contract.
The checked rule splits off the chosen subrange and restores a single
slice after the call. Its updated contents become the next call's
input. The [overlapping example](../tests/framework/range_overlap.cpp)
first reverses elements 0 through 3, then 2 through 5. An array borrow
ends before its cells can participate in the next borrow. This client
mode supports literal arrays and indices, base and offset pointers,
integer reads and binary operations, and return-on-error guards whose
conditions are proved false. It does not split an arbitrary unknown
condition or infer a loop invariant.

The [native client](../Theseus/Applications/ReverseCaller.lean) imports
the public contract adapter and program only. Its
[link](../Theseus/Applications/ReverseCallerLink.lean) uses the new
native implementation. Only the separate
[compatibility test](../tests/framework/RangeOpen.lean) imports the old
caller to recover its exact type, including symbolic entry information.
The test checks the proof term for dependencies on the old caller,
statement script and implementation.

## Retiring storage in a loop

Import `Theseus.Framework.MethodBlock` for nonthrowing receiver methods
and `Theseus.Framework.Progress` for the loop rules. The latter has no
representation or method dependencies.

* `While.prove` takes a logical state, invariant, natural rank and a
  continuation predicate. For an active iteration, it supplies a
  continuation only at strictly smaller ranks. A body that throws must
  establish the predicate for the exceptional path as well. The rank
  alone says nothing about progress inside the body or a callee.
* `While.total` specializes the continuation to a fixed final store.
  `While.consume` specializes the work to a list, pops one item at
  each iteration and requires the guard to agree with nonemptiness.
  All three rules check the actual guard. A proof for one operand
  order cannot stand in for a proof of the comparison.
* `Definition.observe` and `Definition.voidMethod` use a selected,
  linked definition and require dispatch, receiver and storage facts.
  `Flow.withPointer` reserves a local, initializes it in the reserved
  environment and leaves its scope. Each iteration uses a fresh slot,
  including after a previous local has expired.

[ChainPublic](../Theseus/Applications/ChainPublic.lean) supplies the
individual `clear` and `empty` invocation laws for the original list
representation. [ChainClear](../Theseus/Applications/ChainClear.lean)
uses the actual linked declarations. Its invariant keeps the remaining
nodes, the number of expired slots, the common final store and the
original budget. The receiver can be undergoing destruction during
`clear`. The resulting effect retires each reachable node including both
members, preserves the surrounding frame and charges one extra slot
per iteration. The observer consumes only the receiver slot.

These are assisted proofs. Charge the instance-specific projections
and transports in `ChainAccess`, the invariant and method derivations
in `ChainClear`, and the Iris exchange and packaging in `ChainLaw`
and `ChainPublic` to the application. They retain the original list
representation, frame and footprint theorems and the typed scalar
`NodeAt.delete` rule, which proves destruction and release given a live
node and an evaluated pointer. That rule contains no list method body,
source position or iteration. The comparison test imports the old
methods separately. Run `lake env lean tests/framework/Chain.lean` after
building the application and the library.

## Separating a state change from its postcondition

`Theseus.Framework.Settle` provides `cpp_settle` for an indexed Iris
continuation rule. Its input is a proved all-choices segment and an
imported statement for diagnostics. Use
`cpp_settle path yielding resources at stmt` to leave two goals, one
for the heap exchange and one for the resumed postcondition.
`cpp_settle path using law at stmt` checks the exchange immediately
and leaves the postcondition. Both forms check the continuation and
the exit, including the exception and the remaining value stack.
The location labels the goal. It does not authorize the transition.

[Copy growth](Growth.md) uses a decreasing loop and both forms of
settlement. The application supplies its invariant and the laws for
moves, partial construction, release and borrow validity. To inspect
the actual goals with missing premises, see
[GrowthInterface](../tests/framework/GrowthInterface.lean).

## Guarded updates of a borrowed buffer

Import `Theseus.Framework.GuardedMode` for direct methods that test a
guard and may return before the update. Use `cpp_guard_invoke` with the
receiver and then `cpp_guard_run`. The latter repeats
`cpp_guard_step` for the admitted shapes. It can leave an address,
a field lookup, a range fact or a changed store for the user to prove.
A branch returning from an inner block must still unwind the unexecuted
tail, run the applicable cleanup and resume the calling continuation.
`MethodRefinement` separates this method execution from the representation
update. `PairConstructor` and `ScalarDestruction` provide rules for
initialization and destruction of the supported scalar records.

[QueueActions](../Theseus/Applications/QueueActions.lean) supplies the
field and array laws of a circular buffer. Push on full and pop on empty
preserve it. The latter also preserves the output cell. On success
the proof relates the accessed slot to the abstract front or back and
accounts for wraparound. The queue borrows the buffer, so destroying
the queue returns the backing storage to the caller. All five operations
use the original certified contract, including the transition tickets
used in the concurrency proof.

Charge the `Queue*` application files, including layout, teardown and
constructor adapters, to this assisted example. They retain the original
circular arithmetic, physical representation and ghost resource laws.
Only the schema of the old record is needed to identify the starting
storage. The new proofs check the selected bodies in the native header.
The [comparison](../tests/framework/QueueInterface.lean) checks the
original signatures. The serial and parallel links reuse the original
contract clients and independent witnesses. They carry no automatic
client credit.

## Pointer fields, moves and lifetime

Use `Theseus.Framework.FieldMode` for straight-line field effects.
`cpp_fields link [initial, extras]` opens the selected method and tries
`cpp_field_step` repeatedly. To stop after entry use
`cpp_field_enter link with initial`. The premises tie storage, generation,
phase, receiver, field binding and contents to the same member slot.
Taking a pointer out of a record does not prove the right to delete it.
Disposal needs a separate proof about the pointee's storage and lifetime.

For calls between members, `Theseus.Framework.NestedMode` supplies
`cpp_nested_enter` and `cpp_nested_resume`. Supply framed effects for
the called operations. A comparison of receiver roots accounts for
both orders of evaluation. In a move assignment the self case is
checked separately from the case of two disjoint owners.

For construction, import `Theseus.Framework.PublishMode`. Given a
reserved destination use
`cpp_publish link dest using Method.Arg.none spending 0`
for a null initializer with no extra slots spent evaluating it.
`Destination.build` checks the layout, argument binding, initialization,
publication and destructor registration. Arguments can consume slots
between the original reservation and creation of the field.

The [owner implementation](../Theseus/Applications/Owner.lean) supplies
all nine original operations, including move construction and assignment,
self-assignment, reset and destruction. The representation is definitionally
equal to the previous one, checked in a separate comparison module.
This is an assisted proof. Count all `Owner*` modules, including storage,
invariant and lifetime lemmas. Retained handle creation, transfer,
publication, layout and asset laws belong to the original application.
[PointerMethods](../tests/framework/PointerMethods.lean) also tests
the rules on a non-owning cursor and an array owner. Its deliberately
incorrect return exposes the pointer equality at the original C++ site.
Run `python3 tests/framework_import.py` to regenerate these fixtures.

## Searching with two iterator representations

`Theseus.Framework.CostedWhile` gives `While.account` for a guard that
can change the store, stop early, or both. Supply the invariant, a
natural rank, the remaining cost and the result preserved by each
advance. The `checked` relation records what is known after the test.
A false guard can finish at positive rank. A true guard requires an
actual body execution with a smaller rank, the same result, and an
exact equality between the slots spent and the reduction in remaining
cost. The final test also counts. `Guard.andSkip` discharges the short
circuit without a spurious read through a past-the-end iterator.

[Seek](../Theseus/Applications/Seek/Body.lean) verifies the original
open first-match contract with both pointer and record-iterator
operations. It specializes the generalized `MatchesAt` proof to the original
`Matches` predicate. The cursor implementation pays for
calls, temporary object storage and destruction. The generic proof
is independent of any concrete header. The linked
[selection](../Theseus/Applications/Seek/SelectedAt.lean) projects formal
and local names and expression sites from the imported definitions.
The retained syntax template describes the shape of the selected functions.
[The provider](Search.md) rechecks all lookup equalities when locations move.
Run `python3 -B tests/framework_search_sites.py` for a changed header,
an independent client and a same-type operator control.

Count all `Seek` modules as assisted work. The interface comparison
includes the previous generic and selected theorem types and a mixed
specialization control. Run `lake env lean tests/framework/SearchBody.lean`
after building both implementations.

### Reference-array observers

[Slots.Selected](../Theseus/Applications/Slots/Selected.lean) applies the
same `cpp_sites%` and `cpp_match_definition` to the three methods of the
reference array. It reads the pointer field and parameter identities from
the selected class and overloads. The older template supplies class names,
type arguments, signatures and syntax shapes. Its labels act as keys.
The [observer laws](../Theseus/Applications/Slots/Body.lean) admit arbitrary
programs satisfying these lookups and arbitrary representations meeting
`Layout`. They require room for one slot on `size` and two on `slot` or
`at`. Slot access needs an in-range index. Referent access additionally needs
live `Handles` and a `Snapshot` proving what each slot holds. Method results
preserve the pointer identities, including aliases. The proof is assisted
development work. It covers the three observers only. The original
exchange algorithm, executable clients and their audits remain separate.

From a built checkout run

```sh
lake build theseus Theseus.Applications.Slots.Selected Theseus.Library.RefArray.Methods
lake env lean tests/framework/Slots.lean
python3 -B tests/framework_slot_sites.py
```

The final command shifts an included header, regenerates and checks both
native translations, proves the linked methods for integer and tracked
elements at capacities two and four, then replays the generated modules in
`leanchecker`. Returning zero in place of the capacity fails the definition
equality. Loading a fixed slot instead of the indexed slot changes the
expression structure and fails the label association. These are unresolved
proofs. To replay a generated development variant with Ephyra, opt in with

```sh
python3 fuzz/source_views.py --check
python3 -B tests/framework_slot_sites.py --point 376117:9
```

### Traversal without allocation and reference output

[ChainTurn](../Theseus/Applications/ChainTurn.lean) maintains separate
pending and reversed chains. `While.stable` and `Definition.stableMethod`
require per-step inventory preservation, including evaluation of the
test in both orders and retirement of the temporary pointer in every
iteration. `Nodes.reverseSilent` excludes even a temporary allocation
or release at any step before the caller resumes. The list order is the
reverse of the original sequence of nodes, including identities.

[ChainOutput](../Theseus/Applications/ChainOutput.lean) accounts for
a separate output cell at the same generation. The empty case preserves
the value. The other path writes the payload before deleting the old
head. The public postcondition recovers the shortened list, the updated
cell and exact release of that node. Its disjointness premise rules out
the output being a field of that node.

[ChainLifetime](../Theseus/Applications/ChainLifetime.lean) uses
`cpp_publish` for the null head. `Definition.finalCall` checks a
destructor with one receiver call. It keeps the destructor-entry event
and the pending dispatch context. The method uses the new clearing proof.
The `Closing` module factors out the existing physical effects and initial
ticket issuance for use in both paths. Charge the `Chain*` instance
files and those representation laws to the list. The interface and
earlier body comparisons are in [Chain](../tests/framework/Chain.lean).

### Lists interleaved with output references

[This caller](../examples/library/list_interleaved.cpp) declares a scalar
between two list objects. It tests a failed pop, reverses the first list,
then returns early while both lists own nodes. The result is 17. The
[open proof](../Theseus/Applications/ChainCallerSample.lean) uses one
`cpp_client` with the public list contract. The [registration](../Theseus/Applications/ChainCallerRegister.lean)
supplies the binding interpretation and the available operation rules.
Its sibling [generic proof](../Theseus/Applications/ChainCallerGeneric.lean)
accepts arbitrary legal inputs in the original file schema.

`Automatic.Table` pairs each source binding with its entire private
footprint, validity condition, resource assertion and destruction cost.
An operation may borrow a scalar and a list together only after proving
separation from the other live items and from each other. Lookup order
can change temporarily. After the call the frame is restored in lexical
order. The cleanup proof checks the actual interleaved exits, even on an
early return. [ListControls](../tests/framework/ListControls.lean) rejects
overlapping footprints and keeps a wrong answer at the final read.

Run `EPHYRA_SEED=20761607 EPHYRA_TESTS=1 python3 fuzz/automatic_owner.py --family list`
to replay the generated open client, link, outcome and lifetime inventory.
The four boundary shapes are available through `--boundaries`. The list
variant uses the original list campaign's 100 million node cap. Its first
trial at the owner's 500,000 node cap was inconclusive on a clear, reuse
and double reversal, even for the reduced zero-payload case.

### Combining ownership with integer locals

A caller can keep integer locals across classes that manage their own
storage. The [list client](../examples/library/list_value.cpp) constructs a
list before declaring the score. After pushing a node it tests the list
and returns 41. The [owner client](../examples/library/unique_value.cpp)
declares the result before constructing an empty handle. It verifies that
the handle is empty and returns 42. The two declaration orders exercise
different retirement rules.

The [open clients](../Theseus/Applications/Mixed/Clients.lean) each take
the public construction and operation contracts and a `WithInt` contract
for teardown. Each proof is one `cpp_client`. All four parts of the
application boundary matter.

1. Describe a binding with a [table](../Theseus/Framework/Automatic/Table.lean).
   Its laws identify the live root and complete owned footprint. Supply
   the validity and resource predicates, the lexical name, destructor
   when present and the number of slots used during cleanup. Show that
   changes outside the footprint preserve validity.
2. Prove a [local initialization or operation rule](../Theseus/Framework/Automatic/Composition.lean).
   `Table.Introduction` supplies the new binding and accounts for every
   added block. `Table.Operation` receives the actual receiver lookup
   and its spatial resources. Its postcondition accounts for the returned
   value, additional slots, retired blocks and unchanged surrounding
   storage. Both rules quantify over continuations. The
   [list](../Theseus/Applications/Mixed/List.lean) and
   [handle](../Theseus/Applications/Mixed/Methods.lean) adapters are
   handwritten application work.
3. Register these typed laws with
   [`cpp_operation`](../Theseus/Applications/Mixed/Register.lean).
   When [the client tactic](../Theseus/Framework/Automatic/Mode.lean)
   sees such a rule, it tries the whole table and each immediate side of
   a [sum](../Theseus/Framework/Automatic/Union.lean). It checks the
   source and the affected lexical binding before committing. Ambiguity
   prevents selection. A missing proof of a side condition leaves a goal.
   `Table.transactWith` frames every other binding, including objects from
   the other table. `Inclusion.trans` also supports explicit proofs about
   deeper embeddings. Automatic selection tries up to three nested sums
   using [inclusions for either side](PublicClass.md#two-stateful-tables).
4. The [final links](../Theseus/Applications/Mixed/Link.lean) check the
   native header and close the premises with the proved APIs. The resulting
   `Complete` theorems require a reclaimed heap before the machine erases
   memory. The `NormalResult` theorems use adequacy for all finite prefixes.
   [Witnesses](../Theseus/Applications/Mixed/Witness.lean) establish
   separate reachability. The [control](../tests/framework/Mixed.lean)
   rules out swapping the claimed results.

An older integer does not have a scheduled destructor. Our first proof
required one explicit action for every entry, which left the owner
client stuck at the first declaration. The smaller example with just a
scalar already fails that order check. `Memory.interleaveExits` stops
when it has consumed the pending destructors. `Scalar.partition` separates
the remaining integer suffix and `Scalar.scheduled` verifies the actual
instruction order. The [cleanup proof](../Theseus/Framework/Automatic/Deferred.lean)
keeps those resources through every explicit action. It proves that the
last `expire` instruction performs the corresponding releases, including
all their effects on the heap. A scalar newer than an owner still retires
at its intervening explicit action. The original proof for wholly explicit
orders remains available. The local operations in these examples have
normal exits and an empty event word. Destructors can emit events. The
rule does not cover arbitrary operations borrowing a second mutable binding.

Run the fixed examples and controls from a built checkout.

```sh
lake build Theseus.Applications.Mixed.Link Theseus.Applications.Mixed.Witness
lake env lean tests/framework/Union.lean
lake env lean tests/framework/Deferred.lean
lake env lean tests/framework/Mixed.lean
```

The [opt-in generated checks](../fuzz/MixedLocals.md) exercise both
declaration orders, distractor locals and short-circuit conditions.
See the [separate cost table](FrameworkCosts.md#integer-locals-across-owners)
for the application-specific proofs.

### Clients with borrowed storage

[BorrowedClients](../fuzz/BorrowedClients.md) describes the protocol
and how to expose it. Both original FIFO clients use `cpp_client` with
an arbitrary view, an open contract and an entry equality. The adapter
in `QueuePublic` is charged to the library. A separate fixture interleaves
two objects sharing an output variable, with distinct backing stores.
It checks the answer 71, including the effects of failed calls. The two
`ClientArray` modules under the historical library directories supply
only generic automatic storage rules. The dependency check excludes
the old FIFO implementations and callers from these proofs.

The first development pass at seed 591041 plus boundary inputs completed
four of six searches at 500,000 nodes. Two cutoffs survived reduction of
the initial output to zero. All six completed at the original comparison
budget of ten million nodes. The search limit applies to independent
observations. The open caller judgments quantify over the machine rules.

### Scalar allocation of a record

[Pair.describe](../Theseus/Framework/PairSelect.lean) reads the constructor
of a record with an `int` member followed by a pointer. The public
`Pair.Selected.ofLink` rule checks the whole definition and record. This
fragment requires a nonthrowing constructor with two field initializers,
distinct parameters and members, a trivial destructor and the selected
16-byte layout. `Pair.Allocation.make` proves the new-expression for
arbitrary caller continuations and both argument orders. The argument
proofs here preserve the store. Constructing the object requires six
fresh slots including three retired constructor parameters. The
allocation result includes the exact resulting memory.

[Allocate](../tests/framework/Allocate.lean) proves the imported
`new sensors::Slice(0, nullptr)` expression and rejects an aliased
parameter schema. Running `python3 tests/framework_import.py` checks
the same proof after moving both sources and changing names. This
example covers the allocation expression alone.

[ChainInsert](../Theseus/Applications/ChainInsert.lean) uses the rule
with a recursive pointer. The outer invocation adds two more parameter
slots. `cleanupAssignment` projects the head after allocation.
[ChainAPI](../Theseus/Applications/ChainAPI.lean) provides the complete
original list specification. Charge the selected layout and all
`Chain*` proofs, including the frame lemma and the retained storage laws
in `Addition` and `PushResult`, to the assisted implementation.
`ChainLink` applies the existing two-list client to this implementation.
The proof of reclamation precedes the final observation. The separate
`ChainResult` uses the execution witness to establish the exact answer 42.

### Search over a borrowed view

[Search](Search.md) gives the checked interface for a range and
two iterator policies. The open clients use `cpp_client` on a direct
observation and on a guarded call with a different continuation.
`tests/framework/SearchClient.lean` shows how to resume at an
unproved equality. The [opt-in campaign](../fuzz/SearchClients.md)
uses both forms for each input. The library-specific operation
dictionary, aggregate interpretation and cleanup proof count as
handwritten input.

### Short-circuit tests on live objects

With [the automatic ledger](../Theseus/Framework/Automatic/Mode.lean),
`cpp_client` can compose boolean-returning operations in `&&`, `||` and
`!`. A [list client](../tests/framework/guarded_pop.cpp) uses two tests.
The first skips a destructive pop on a second list. The second consumes
one node and returns through a live output reference. The [move client](../tests/framework/guarded_move.cpp)
reads both handles and returns a literal inside the second branch. Both
paths discharge the remaining objects on exit.

[Expression.gate](../Theseus/Framework/Automatic/Gate.lean) proves the
machine branch that follows evaluation of the first operand. Its `Right`
premise either preserves the current ledger at zero additional cost or
requires a proof of the second expression starting at the updated ledger
and slot count. It applies to modeled boolean values and public expression
rules with an exact slot cost and empty observation word. An unresolved
symbolic guard needs a split or an additional lemma.

`python3 -B tests/framework_gates.py` checks both fixed programs, including
the open theorem's dependency on both short-circuit constructors. The
following opt-in campaign keeps the two original generators and changes
their caller structure. It checks the allocation order by acquisition
identity, replays one pilot, and requires an independent witness refuting
a wrong result. Even identical node payloads do not allow the release
order to change.

```sh
for family in unique list; do
  EPHYRA_REPLAY=71025907:0 EPHYRA_SEED=71025931 EPHYRA_TESTS=1 \
    python3 -Bu fuzz/automatic_owner.py --boundaries --variant gated --family "$family"
done
```

### Local owners, exceptions and two interfaces

[OwnerClientC](../Theseus/Applications/OwnerClientC.lean) uses five
objects, moving from an older object to a younger one, testing a
moved-from object and adopting a released allocation. The result is 47.
In [OwnerRegistration](../Theseus/Applications/OwnerRegistration.lean)
a `cpp_ledger` declaration supplies a predicate on the live objects, a
cleanup cost and the proof for that cost. Register typed command and
expression rules with `cpp_operation`. Each rule still has to supply
the transition over the machine with the corresponding heap and frame.
For a new domain, supply the ownership laws, including preservation of
unrelated objects and cleanup after the final observation. All the
`Owner*` rules are charged to this application.

[Remit](../Theseus/Applications/Remit.lean) proves a single open
claim about [payment.cpp](../examples/library/payment.cpp). It takes
the owner contract, a zero-argument observation and an entry equality.
The addition can evaluate either operand first. On the throwing path
both owners leave scope before the handler returns the integer 36.
[RemitLink](../Theseus/Applications/RemitLink.lean) checks the same
entry with two include roots and independently proves both links.
The literal and computed bonus use separate assisted body proofs.
The [wrong-answer control](../tests/framework/MixedControls.lean)
checks the precise remaining arithmetic obligation. The observation
alone also works with the empty ledger in the thermometer example.
The automated fragment here supports a lexical main block or a
try block with a single integer handler, silent independent operands
and the registered acquisition and update forms.

After building the links, run the optional campaign with
`EPHYRA_SEED=20761529 EPHYRA_TESTS=1 python3 fuzz/automatic_owner.py --variant all`.
This compares one draw across the original caller and both mixed
variants. Each needs an open proof, link, reachability and disposal
evidence. During development the original second caller stopped on
line 7 at a move in the opposite direction. Selecting two distinct
positions in either order repaired it. Record this as a retry.

### Registering operations without circular prerequisites

A local `cpp_ledger` provider supplies an interpretation of the abstract
items and a cleanup rule. Each `cpp_operation` must make progress.
During a client proof, the search remembers the operation form and
source expression on the current chain of prerequisites. If the same
pair recurs before that chain is discharged, the diagnostic identifies
the source and the unresolved operation. Sibling paths have independent
chains. Separate calls to the same method remain possible.

The [cycle control](../tests/framework/Cycle.lean) registers a logically
valid rule requiring its own conclusion. It used to time out at the
first declaration. The [first](../Theseus/Applications/OwnerLaunchA.lean)
and [second](../Theseus/Applications/OwnerLaunchB.lean) owner callers
use the launch entry conditions for an arbitrary program. Each needs
only the public owner operations. The [link](../Theseus/Applications/OwnerLaunch.lean)
supplies both the entry equations and the new implementation. The
unchanged public file parameters remain an application charge.

### Checking restored state in a handler

The [second caller](../examples/library/recovered.cpp) passes two
post-increments to the same call. Each argument must execute as a unit,
and either one can come first. `cpp_client` applies the registered
initializer rule and proves all six orders of the three arguments.
The two possible results are 38 and 193. On the exceptional path the
handler compares the restored referent with the caught value. The
impossible return of 255 is eliminated by the checked comparison.

[RestoreOpen](../Theseus/Applications/RestoreOpen.lean) and
[RecoverOpen](../Theseus/Applications/RecoverOpen.lean) use public
operation summaries. The stronger continuation proofs also retain the
destructor event, including on propagation out of the initializer.
[RestoreResults](../Theseus/Applications/RestoreResults.lean) links the
changed caller to the separately verified header. The two outcome
witnesses and the reverse implication are checked separately.

The initializer adapter, source projection and header-specific recovery
laws are application work. To exercise both caller shapes and check their
results and cleanup events, run
`EPHYRA_SEED=20761807 EPHYRA_TESTS=1 python3 fuzz/automatic_guard.py`.
The opt-in `--boundaries` option adds four fixed inputs.

### Working with residual conditions

[Conditions](Conditions.md) walks through `cpp_vc_run`, annotation and
individual goal replay. A caller can state the normal and exceptional
postconditions, cost and footprint as Lean predicates in `VC.Effects`.
The deterministic examples cover assignments, an arbitrary-length loop,
a branch, cleanup during an exception and a repaired invariant. Use
`python3 -B tests/framework_conditions.py` to compare the obligations
before and after the common solver and check the negative controls.

### Pinned external circular buffer

[The span guide](../fuzz/Circular.md) explains how to supply the
operation and recovery contracts. The caller sees no implementation.
`CircularWindow` and `CircularWeighted` use only the initial state of
each native unit. For comparison, `CircularOriginalWindow` and
`CircularOriginalWeighted` keep the launch entry schemas, including
their arbitrary filename and paired public provider. The launch
`Client.Provided` declaration now lives in `Ring.Provision`. Both
pairs of open proofs use `cpp_client` and are linked independently
to the same previously verified header. Only the comparison pair
needs the old entry schemas. The type checks are in
[CircularOpen](../tests/framework/CircularOpen.lean).

Count the `Circular*` rules, operator and iterator dispatch and the
retained entry support as application work. The initial window script
left six shape and endpoint obligations. The loop rules for the weighted
case use the prefix and accumulator laws described in the guide. Report
those supplied laws separately from the final closed invocation.
The linked answers are 20 and 50. The independent refill fixture returns
14 and contradicts the alternative full-buffer result 13.

### Verifying an external application

[External verification commands](Verify.md) describes the single-header
workflow with the native importer, a public contract and independently
checked implementation, caller and witness. The default command requires
all evidence, checks translation freshness and runs the kernel replay.
Use `report --unit Client` for unsolved Lean goals while working on a caller.
Run `bash tests/framework_driver.sh` for two verified inputs and controls
including a private helper using the evaluator.

### Two contracts on the same state

[HistoryClients](HistoryClients.md) shows how to match a method family to
the same abstract views as its local setup and cleanup contract. It covers
automatic calls with caught refusals, an early capacity observation and
the separate assisted proof of two failed reserves and a successful retry.

### Placement and nested conditions

[Renewal](Renewal.md) selects an integer placement expression and updates
its indexed cell while retaining a separate frame. [Conditions](Conditions.md)
covers nested branches, including replay of a single arithmetic obligation
with its branch hypotheses.

## Construction failure before registration

The module `Theseus.Framework.FailedMode` supplies `cpp_unwind`. Its goal
`Framework.Failure.Verified p ⟨entered, failed, restored, answer⟩` lists
the completed members in destructor order, failed receivers from inner
to outer, the value of a borrowed integer on arrival at the handler,
and the final result. The two lists contain class names. Their actual
destructor keys come from the imported program.

`Applications.AbortChild` proves that the first child restores 40 when
the second throws 2. The third has not started. Neither the failed
child nor the parent enters its destructor. In `Applications.AbortBody`
both members complete before the constructor body throws. The destructor
of the younger child writes 8 before the older one restores 31.
Catching 7 then returns 24. Only the target proposition and
`cpp_unwind` occur in each proof.

The proof follows the actual declaration, construction and publication
steps. At a pending registration `Aborted` checks the constructing,
unpublished receiver. `Pending` scans reserved or ended slots and
`Completed` identifies the live prefix. The resulting queue is proved
equal to the machine member actions. `Retire` consumes the queue using
verified destructor calls and resumes the same exception. A
`Checkpoint` records the pre-handler cut, storage reclamation up to the
live exception, the original generation of the restored integer, the
framed update and an Iris action. The argument to the handler uses that
permission. `Verified.main` yields the program WP and
`Verified.observed` fixes the word of adoptions followed by reverse
entries for every finite completion, excluding failed receivers.
The witness module uses a separate execution proof. The exact result
module combines existence with the WP.

The automatic path supports a direct local construction with one
integer reference, direct class member initializers, an integer throw,
normally finishing leaf destructors with empty bodies or an assignment
through a reference, and a returning integer catch by value. It covers
both implicit nonthrowing and explicitly potentially throwing
destructor signatures. It does not cover arbitrary bases, delegating
constructors, throwing destructor bodies, placement construction or
array rollback. Inspect residual member inventory, restored value,
handler result or continuation goals. The paired controls are in
`tests/framework/UnwindControls.lean`.

An opt-in property varies the throw position and saved and caught
values. It reuses only the Ephyra Guard integer draw. Each draw makes
three native imports, three automatic proofs and three independent
witnesses, with exhaustive small-program and four native checks per
case. No run is scheduled.

```sh
EPHYRA_SEED=6041217 EPHYRA_TESTS=1 EPHYRA_REPLAY=6041214:0 python3 fuzz/member_unwind.py --boundaries
```

## Exceptions at a nonthrowing boundary

Import `Theseus.Framework.BoundaryMode` and state the expected live
exception payload and final outcome. For example, the [function
call](../tests/framework/strict.cpp) raises 38. Its enclosing
`noexcept` function blocks propagation to the outer integer handler.

```lean
open Theseus.Framework.Boundary
example : Verified strict 38 (.stopped reason) := by cpp_boundary
example : Verified permitted 38 (.caught 38) := by cpp_boundary
```

The [second program](../tests/framework/permitted.cpp) changes the
wrapper to `noexcept(false)`. A [constructor](../tests/framework/gate.cpp)
and [its throwing variant](../tests/framework/declined.cpp) exercise
the same rules with an additional automatic object. The constructor
raises 17 through a helper. The handler can return 34 only in the
throwing variant.

[Boundary.stop](../Theseus/Framework/Boundary.lean) checks the actual
unwind target. `boundaryWP` supports arbitrary underlying handlers,
frames and continuations. `Verified.stopped` excludes normal returns
and allows exactly the specified termination reason. `Verified.caught`
excludes termination, checks the answer and requires complete
reclamation in a live state before main returns. The termination
cases check the live exception object at the barrier. They make no
claim about reclamation after termination or about which frames a
native implementation unwinds. The proof covers all admitted steps
of the modeled machine.

The [tactic](../Theseus/Framework/BoundaryMode.lean) supports direct
unary calls, simple local construction, integer throws, lexical frames
with no pending destructor actions and a returning integer handler by
value. An aborted construction on the path to a handler must have no
completed subobjects. Use the [separate unwind rules](#construction-failure-before-registration)
for partial construction with completed members. Wrong payload and
policy claims leave [goals at the throw](../tests/framework/StopControls.lean).
The [exact results](../Theseus/Applications/StopExact.lean) combine
the [automatic proofs](../Theseus/Applications/StopProof.lean) with
[independent witnesses](../Theseus/Applications/StopWitness.lean) and
refute the opposite policy.

The [opt-in property](../fuzz/exception_boundary.py) varies identifiers,
source positions, nesting and payload. Each Ephyra Guard draw exercises
both policies and both calling forms. Native runs link a separate
`std::set_terminate` observer returning status 254. Handler returns
are in 1–252. The observer distinguishes termination from a normal
return. Only the model specifies the reason string.

```sh
lake build Theseus.Applications.StopExact
lake env lean tests/framework/StopControls.lean
EPHYRA_REPLAY=470373:0 EPHYRA_SEED=470379 EPHYRA_TESTS=1 python3 fuzz/exception_boundary.py --boundaries
```

## A counted callback and a framed caller

Import `Theseus.Framework.CountedMode` for an annotated loop that calls
a reference operation, decrements the remaining count and returns the
updated cell. The [body example](../tests/framework/CountedBody.lean)
debits two units per step. Its invariant gives the value of the live
reference with `r` iterations left.

```lean
    Counted.Annotated program (countedName "settle") x k (x-2*k)
      (fun r => x-2*(k-r)) := by
  cpp_verify
```

The judgment unfolds to the public `CountEffect`. The annotation supplies
the argument to `counted_loop_canonical`. The source rule checks entry,
exit, every callback and the remaining-count variant. It maintains separate
ownership for the reference and count, then retires the count local.
The callback hypothesis must return the new value and update that same
reference. The rule accepts `RefSpec` with equal updated cell and result,
or the corresponding `CanonicalRefEffect`. It does not inspect a callback
implementation. `cpp_enter` leaves the arithmetic checks and callback
preconditions available individually.

The [caller](../tests/framework/CountedClient.lean) uses only the public
effect with `cpp_client`. This mode handles two integer literal
initializers, a local initialized from a reference/count call, then a
return adding its result to the original count. The descriptor and
literal values come from the import. `Matches` checks both entire
functions in the respective proofs. The call rule covers both argument
and addition orders. A missing or competing contract leaves an existential
effect goal with the actual key, values and call site.

`python3 -B tests/framework_counted.py` checks the independent body, debit
operation, caller, link and execution witness. It also checks wrong
initialization, stale and competing callback contracts, missing and
competing count effects, and a wrong result. The grammar of the
outer caller and the count-decrement loop is fixed. Other loops can
use the [while conditions](Conditions.md).

The [opt-in comparison driver](../fuzz/scalar_comparison.py) keeps the
launch scalar and counted-loop inputs, oracles, complete model checks,
compiler comparisons and first-draw controls. Each positive declaration
is checked alone with one invocation. A separate link discharges the
open contracts and an adequacy theorem handles all finite prefixes.
Only the witness module uses the fixed interpreter. The final audit checks
the declared loop and scalar domains, closed result, witness, dependencies
and axiom set. The launch mutation proofs run after that separation.
The first three families use specification-only bodies. The counted body
uses the declared `n+k-r` invariant and the callback is specification-only.

```sh
lake build theseus Theseus.Framework.CountedMode Theseus.Library.Execution Theseus.Logic
python3 -B fuzz/scalar_comparison.py --frozen
python3 -B fuzz/scalar_comparison.py --frozen --family loop --point 20261218:0
EPHYRA_TESTS=1 EPHYRA_SEED=470351 EPHYRA_REPLAY=20261218:0 \
  python3 -B fuzz/scalar_comparison.py --draw --family loop
```

The frozen command accounts for 17 reference, 18 branch, 17 framed and
19 loop rows. All 71 callers and 71 top-level bodies are separate tasks.
The 19 additional callback bodies have their own first attempts. An
unsupported or unresolved case retains its compiler and Lean output and
the command exits unsuccessfully for an incomplete run.
