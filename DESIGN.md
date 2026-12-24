# Design decisions and proof boundary

Theseus targets hosted C++20 on x86-64 Linux, using LP64. The language
authority is ISO/IEC 14882:2020. Clause links use the public working draft
[N4861](https://timsong-cpp.github.io/cppwp/n4861/). The draft is a
comparison reference, and later defect resolutions are not silently imported.
All Lean definitions and proofs are original. The projects discussed below
are design references only.

## What should count as one transition?

[CompCert Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
distinguishes locations and values, tracks control with continuations, and
uses evaluation contexts to express different orders. Its safety discussion
also illustrates why observing a safe execution does not establish safety in
other orders.

[Our relation](Theseus/Semantics.lean) acts on a live state with a list of
instructions, an operand stack and memory, or a final state with an outcome.
The first instruction is active. The rest is its continuation. For instance,
a block enters a scope, schedules its body, then schedules cleanup. A return
evaluates its operand before unwinding to the current call delimiter. The
unwinder preserves intervening scope exits, including those crossed by
`break` and `continue`. Each jump pauses at cleanup so a destructor
can throw to a still-active handler and cancel the jump. User calls, recursion and destructors take ordinary
machine steps. Fuel counts administrative transitions as well as evaluations.

The relation is defined before [the executable machine](Theseus/Machine.lean)
in the import graph. Its rules do not call `step`, `dispatch` or `run`.
`BinaryPlan`, `Select` and `BinaryResult` specify sequencing, branching and
the application of a primitive through inductive premises. `Declaration`
and `Initialization` distinguish reference binding, destination reservation,
class result identity, the final scalar store and their failure cases. Other rules use
shared, total semantic operations, including numeric conversions, storage,
binding, continuation manipulation and fault handling. A change to these
operations changes the specification. The correspondence proofs alone
cannot expose an incorrect shared primitive. This is why memory lemmas,
independent result oracles and differential examples all matter.

## Why reduce one scalar occurrence at a time?

A call-leaf permutation cannot place a conversion after an outside call
unless it treats the conversion as a separate event. Replaying grouped
operators after all calls can hide a fault. [D68 and D69](DISAGREEMENTS.md#d68--an-unwrapped-glvalue-was-read-too-early)
give failures of both kinds. Static dependencies could order the events,
but a list of linear extensions alone says nothing about a skipped operand,
a throwing prefix or a pair of conflicting unsequenced accesses.

Following the question addressed by [Csem's contexts](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec's enumeration](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
[Ready](Theseus/Scalar.lean) specifies the next enabled reduction using a
one-hole context. The [enumerator](Theseus/ScalarChoices.lean) walks the
residual tree. A completed child retains its value in place. A parent can
then act without moving or recomputing its children. Returning a glvalue
does not read it. A call body runs with its caller's context suspended.
This last constraint and the parameter grouping rule below come from
C++20, independently of CompCert's C semantics.

[Trace](Theseus/ScalarTrace.lean) quantifies over the effects of an action,
including state changes and abrupt exits. For the same effect relation,
`trace_choices_iff` gives identical finite event traces and endpoints for the
enumerator and the inductive rules. Paths identify *occurrences* within
one activation. Theorems cover consumption, no duplicate event paths,
child-before-parent order, ordered siblings at arbitrary depth, skipped
right operands and absence of events after an abrupt exit. These facts
alone establish neither a translation theorem nor C++ language fidelity.

## Which evaluation orders and theorem assumptions apply?

[CompCert Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html)
enumerates candidate transitions. Its soundness theorem accounts for a
possible world failure, and completeness requires a trace possible in the
world. Theseus is closed to external calls, volatile accesses and program I/O.
There is no external world parameter. It has explicit fault outcomes and a
fixed executable schedule as well as a bounded search of its unrestricted rules.

* `Step p .all` permits either whole-operand order for ordinary binary
  arithmetic and comparisons. It also permits permutations of indexed
  arguments, keeping a member call's receiver first. The fixed run takes
  source order and restores parameter positions by index. Parenthesized
  constructor arguments follow the call rule. Braced initializers keep list
  order. See [expr.call](https://timsong-cpp.github.io/cppwp/n4861/expr.call),
  [dcl.init.list](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list) and
  [intro.execution](https://timsong-cpp.github.io/cppwp/n4861/intro.execution).
* The C sequencing rules cannot simply be reused. Under
  [expr.ass](https://timsong-cpp.github.io/cppwp/n4861/expr.ass), the right
  operand is evaluated before the left and the result designates the left
  object. Shifts, subscripts and comma are left first. Logical operators and
  the conditional operator schedule only the selected operand.
* For [expr.eq](https://timsong-cpp.github.io/cppwp/n4861/expr.eq), the
  complete-object versus unrelated one-past case has an additional equality
  rule. The fixed run chooses unequal. `CompleteExtent` relates a pointer's
  arithmetic block to its complete owner and extent. A cached view of
  a complete array has extent one and names the same owner as the array.
  `UnspecifiedEquality` requires different owners and opposite endpoints.
  [D34](DISAGREEMENTS.md#d34--a-whole-array-view-hid-a-permitted-equality)
  illustrates why a complete search can still expose a missing language
  rule. Sibling members follow the layout model below.
* `Step p .fixed` retains the same rules with the discretionary choices
  fixed. For unsequenced arithmetic and comparison trees made entirely
  of call leaves, `interleave` permits a permutation of those leaves across
  either operand. `replayCalls` places results back at their original leaf
  indices and evaluates operators in the original grouping. This permits
  1324 as well as 1234 in a four-call sum. The fixed policy visits leaves
  from left to right. The [proof tests](tests/Choices.lean) derive both
  schedules.
* Can another function run between a child and its caller? Under N4861
  [[intro.execution]/10–11](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#10)
  and [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8),
  argument effects precede entry into the function. An independent body
  can run between two such executions across a built-in `+`. Initializations
  of different parameters of the same call are indeterminately sequenced
  as units. Following the separation of relational choices and executable
  enumeration in [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
  and Cexec, `nestedOrder` uses an inductive [shuffle](Theseus/Sequencing.lean)
  of [call chains](Theseus/Evaluation.lean). Each direct unary free call
  around another free call adds a parent stage. A stage runs to completion
  before the next starts. Calls with multiple arguments, receivers and
  temporary materialization stay together. No schedule can split the two
  parameters of `pair(f(g(i)), h(i))` in this way.
* A result slot belongs to a leaf occurrence. A returned reference remains
  an alias and a scalar result keeps its value. `saveCall` passes the latest
  result to the next parent in the same slot. An exception discards pending
  stages through normal unwinding. On success the original tree consumes
  the final values. See [D36](DISAGREEMENTS.md#d36--an-independent-call-between-a-child-and-its-parent)
  for the initial regression.
* When is a returned reference read? The answer can change an array
  write. Following [cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md),
  the frontend retains Clang's conversion nodes. Each supported scalar
  conversion between a free call and its unary caller gets its own stage.
  The ordinary `cast` instruction applies at that point. Under
  [[conv.lval]/3](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3)
  the load captures the value of the designated object. Direct reference
  binding under [[dcl.init.ref]/5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#5)
  preserves its location. An independent call can run on either side of
  the load. Staging the existing `NoOp`, integral, Boolean and pointer-to-Boolean
  conversions also preserves a later [[conv.integral]](https://timsong-cpp.github.io/cppwp/n4861/conv.integral)
  conversion of the captured value. Each stage counts toward the search
  bound even if it adds no distinct observable outcome. A plain variable
  argument, an intervening record operation or an unsupported conversion
  cannot start a chain. See [D37](DISAGREEMENTS.md#d37--the-load-between-two-function-bodies).
* For the [two-worker example](examples/publication.cpp), the fixed
  policy chooses a load that observes the release store. The unrestricted
  relation adds a missed load. A single trace cannot certify freedom from
  UB on every path.

The [scalar region specification and guarantees](docs/Evaluation.md)
explain exactly when the context rules apply. `scalarOrder` can enter a
region before either operand. `scalarNext` can resume with any enabled
occurrence. The deterministic `resumeScalar` rule uses the first ready
action. After a successful call it restores only the returned value at
the hole. Abrupt propagation discards the suspended region. The older
alternatives still supply candidate paths in the formal machine. Their
equivalence to a subset of the new traces is an open general proof obligation.

## What does an exclusion mean?

[EvidenceFor](Theseus/Observation.lean) specifies three judgments for
a predicate on outcomes. A reachable judgment includes a witness and a
semantic derivation. Exclusion requires complete exploration and the
absence of any derivation satisfying the predicate. An inconclusive
result requires a cutoff and no witness in this search. `evidence_iff`
proves the executable check in both directions for the actual
`explore p nodes fuel arity` report. A hand-constructed report cannot
certify anything about a program. `evidence_persists` carries a positive
result into any complete exploration, independently of traversal order.

Normal return, UB and unsupported execution are independent predicates.
A program can have witnesses for all three. A negative normal query
excludes a derivation in the current Lean relation for the elaborated
program. It gives no source-level guarantee by itself. In particular,
a complete singleton produced by an inadequate relation can be wrong
([D68](DISAGREEMENTS.md#d68--an-unwrapped-glvalue-was-read-too-early)).
All CLI queries leave semantic coverage unassessed.

[Comparison](Theseus/Comparison.lean) separates the review of a whole
defined program from exploration. An unassessed or incomplete fragment,
an unresolved interpretation, an open standard ambiguity or an
implementation-defined choice without a recorded resolution blocks
escalation. A positive review names the fragment and provides the target
and flags, translation evidence and independent justification of
definedness. The review contents are trusted inputs. Nonempty fields
alone cannot verify their accuracy. For example, the open destruction
question in [D65](DISAGREEMENTS.md#d65--a-temporary-throws-after-construction)
remains ambiguous regardless of how many compilers agree.

`potential_iff` checks the remaining conditions for a candidate discrepancy
against a supplied successful native byte. The search must finish and
the relation must have exactly the nonempty, independently expected set
of ordinary results in 0 through 255. The observed byte must be absent.
This excludes any modeled UB ([intro.abstract]/5), termination,
unsupported execution or truncation such as mapping −1 to 255.
`Candidate.excludes` and `Candidate.no_fault` are consequences about
the model. Verifying the source, standard analysis, native build, exit
protocol and review remains external. Even a candidate requires investigation.

## How does bounded exploration work?

[`successors`](Theseus/Explore.lean) starts with the ordinary machine step
and adds the nine alternative rules of `Step p .all`. [Permutation generation](Theseus/Permutations.lean)
inserts each indexed argument at every possible cut. It keeps the receiver
first for methods and skips the already executed source schedule. Braced
constructor arguments stay in list order. A call tree replays operators in
the original grouping. The remaining choices reverse ordinary operands,
compare unrelated one-past addresses or miss a publication.

[Depth-first traversal](Theseus/Traversal.lean) tracks remaining transition
fuel separately for each branch. A shared node budget pays for each state
removed from the work list, including finals. Before generating permutations
the interpreter compares the number of movable arguments or total call stages
with the arity bound. Above it, the interpreter follows just the fixed step
and records a cutoff. The CLI restricts this option to seven to bound the
factorial work of an individual expansion. Context selection itself has no
factorial list. Node and depth budgets apply to successive reductions, with
the existing arity check still made at a shared call-tree entry.
One or zero movable arguments
never require a permutation choice. Neither budget measures host time
or memory within shared primitives.

The optional [breadth-first search](Theseus/Coalesce.lean) uses the same
successor function and charges one node per job removed. It checks new
jobs against pending jobs with the same fuel. The [comparison](Theseus/StateMatch.lean)
can succeed only by producing an equality proof for the complete state,
including continuation, values, scopes, blocks and the tree shape of each
cell map. A different shape or a comparison depth over 256 can retain
redundant work. No inconclusive comparison drops a job.
`coalesce_sound` covers every observation even on an incomplete search.
`coalesce_complete` covers every finite outcome when all jobs finish
without a cutoff. `coalesce_matches` proves equality of membership
with any complete depth-first run when both finish.

Each reached final state contributes an observation, including faults
and termination. The CLI prints distinct lines in discovery order.
`complete` means every job finished and every expansion was covered.
A cutoff leaves the positive membership theorem intact. It gives no
evidence that a particular result was missed or that any path diverges.
These guarantees concern the Lean relation's choices. They exclude
general interleavings inside a stage, general concurrent execution
and unspecified values for non-`this` accesses during construction.

## What exactly did Lean check?

| Result | Meaning |
| --- | --- |
| `step_sound`, `initial_sound` | Each labeled executable transition has a derivation under either policy. A reported core outcome has a finite derivation from the initial state under the unrestricted rules. |
| `progress`, `final_no_step` | Each live state can step, including to a fault. No final state steps. |
| `step_complete`, `fixed_deterministic` | Every fixed transition is reproduced and its successor is unique, for all states. |
| `run_sound`, `run_complete` | A successful run reaches a final state. Each finite terminating fixed derivation is reproduced for every sufficiently large fuel bound. |
| `reachable_complete`, `deterministic_complete` | If every unrestricted reachable state has at most one successor, the converse holds there and every unrestricted terminating result is reproduced. |
| `terminates`, `unique_complete` | A weaker uniqueness condition suffices if all schedules terminate. Accessibility of the unrestricted successor relation plus one common final outcome implies eventual reproduction. |
| `mem_permutations_iff`, `mem_orders_iff` | List membership characterizes precisely the permutations and the receiver constraint, without equality tests on expressions. |
| `mem_shuffles_iff`, `chain_projection` | The enumerator gives exactly the inductive shuffles. Projecting to any leaf index gives its input chain in order with all occurrences preserved. |
| `Recorded.push`, `parent_ready`, `replay_ready` | Saving a result extends the prefix invariant. A parent has an argument and a completed schedule has one current result per leaf, assuming each completed stage supplied a value. |
| `callPlan_iff`, `saveCall_iff`, `Examples.nestedCalls_iff` | Stage dispatch and result saving agree with the respective inductive rules. The reference example has exactly three outcomes, 1, 5 and 6. |
| `conversion_projection`, `capture_load` | Every permitted schedule of the eligible leaf retains the child, conversion and invocation in order. Two fixed or unrestricted steps load and record the value from the current memory. |
| `Examples.capturedArgument_iff` | The throwing parent example has exactly four observable results, separating the value passed into the call from the state at handler entry. |
| `successors_sound`, `successors_complete` | Each successor is permitted. Every unrestricted step appears when the expansion was complete. |
| `traverse_sound`, `traverse_complete` | A work list with sound expansions yields reachable results. Complete traversal with covering expansions finds every reachable final result. |
| `explore_sound`, `explore_complete`, `explore_iff` | Results of complete searches coincide with `OutcomeOf`. Soundness also holds when the search is truncated. |
| `Examples.argumentChoice_iff` | Kernel evaluation and completeness prove the two possible outcomes of a call with two postfix increments, excluding every other result. |
| `Examples.wholeArrayComparison_iff` | The set of normal results for two distinct whole arrays is exactly 0 and 1, independent of view creation order. No fault is reachable in this example. |
| `exhausted` | Running out of fuel means exactly that many fixed transitions lead to a live state. There is no inference about divergence. |

Successor uniqueness is stronger than outcome uniqueness. Even swapping the
two literals of a sum can change the continuation without changing the answer.
The two completeness statements make the different hypotheses explicit.
[The audit](tests/Audit.lean) also checks the equivalence lemmas for the
auxiliary relations and [the storage lemmas](docs/Memory.md). It permits only
Lean's standard `propext`, `Quot.sound` and `Classical.choice`.

## Which Clang facts survive translation?

[BRiCk](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-brick/README.md)
separates syntax from core semantics, and
[cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
treats an elaborated translation unit and its flags as inputs to translation.
We keep a small [typed AST](Theseus/Syntax.lean) with Clang declaration
identity, selected callees, types, value categories, reference binding,
implicit conversions, source positions and lifetime effects. Losing an implicit
load can silently turn a copy into an alias. Losing a full-expression boundary
can extend a temporary's lifetime. The frontend checks an allowlist and
synthesizes boundaries for some trivially destructible temporaries. See
[the translation decisions and clause checks](docs/Frontend.md).

**Trust boundary.** Clang parsing, diagnostics, overload resolution, its JSON
format, and the Lean translation from JSON are outside the correspondence
proof. The AST is annotated, with no dependent well-typedness certificate.
The theorem starts at a Lean `Program`. Clang rejection and unsupported
translation diagnostics precede it. Core faults are covered by the theorem.
The Lean kernel checks the proofs. Producing and running the native CLI
also assumes correctness of the Lean compiler, runtime, native toolchain,
OS, argument handling and result formatting. Optional tracing repeats the
pure step sequence for diagnostics. Rule names and trace counts are measured
test instrumentation. No Rocq sources or extracted executables enter the build.

## How are integers and objects represented?

Integer values use Lean's mathematical `Int`. An 8-bit byte, 32-bit
`int` and `unsigned int`, 64-bit `long`, `unsigned long` and pointers,
and two's-complement signed values are target choices. Booleans are 0 or 1.
The target is little-endian. Byte access is excluded. Signed arithmetic
overflow is diagnosed. Conversions use congruence modulo the destination
width, unsigned arithmetic wraps, and division truncates toward zero.
The signed minimum divided by minus one is UB for both division and
remainder. Shift counts must be in range. C++20 signed right shifts round
down and left shifts use congruence. See
[conv.integral](https://timsong-cpp.github.io/cppwp/n4861/conv.integral),
[expr.mul](https://timsong-cpp.github.io/cppwp/n4861/expr.mul) and
[expr.shift](https://timsong-cpp.github.io/cppwp/n4861/expr.shift).

[Ramananandro's object-model work](https://gallium.inria.fr/~tramanan/cxx/)
raises two separate questions. Which subobject does a glvalue identify, and
which operations are valid during construction and destruction? We use fresh
allocation identifiers, element indices and owned member objects.
For the supported fields the implementation records natural LP64 offsets
for comparison. An adjacent field does not extend an allocation's bounds.
References borrow a location. Construction registers cleanup on success.
Scope exit runs actions in reverse order, retiring intervening scalars.
A destructor may still use members. A second destruction is rejected.
Temporary materialization, lifetime extension and heap transfer preserve
identity. See [memory decisions](docs/Memory.md) for the 64-bit pointer
token, allocation limits, lifetime rules and remaining layout exclusions.

The earlier object research predates C++20 prvalues and mandatory direct
construction in many same-type initializations. We preserve one result object
in those cases and use the compiler-selected copy or move constructor otherwise.
No code from that development enters this implementation.

## Which temporaries move with an initialized object?

A reference member can extend an independent complete temporary. An
ordinary argument may be evaluated between two such bindings. Following
[cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md),
translation preserves this distinction in the typed tree. Following
[the object and construction work](https://gallium.inria.fr/~tramanan/cxx/),
ownership follows the containing object for a genuine subobject. A
reference is an alias and contributes no such ownership edge.

For N4861 [[class.temporary]/6–7](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6),
`extended` marks a completed materialization. The initializer owns all
cleanup until it succeeds. [Under unwinding](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3)
a pending mark alone does not reorder cleanup. Completion of an
array element can change which destructor must run first. After
success, [the relation](Theseus/Cleanup.lean) selects the result root
and all marked roots. [Separated](Theseus/Sequencing.lean) classifies
each occurrence in order. Its correspondence with list partition,
multiplicity and filter theorems apply to storage and destructor entries
separately. `mark_preserves_cleanup` proves that the pending actions and
exceptional leave are unchanged. `promote_spec` fixes both resulting
lists and preserves every block. The proof assumes the translated
lifetime annotations. Two [kernel examples](Theseus/Examples.lean)
distinguish direct binding from the expired result of passing a temporary
through an identity function. See [D38–D40](DISAGREEMENTS.md#d38--extending-a-temporary-through-a-reference-member).

### Can rollback invalidate a completed element's reference?

In [this example](examples/rollback_reference.cpp), the second element
throws and the first destructor uses its reference. Registering the
array's rollback action at reservation put that action behind the
referent's destructor. Waiting until the whole array succeeds to correct
the order is too late. Moving the action before every temporary at every
attachment would also change the ordinary argument control in
[D54](DISAGREEMENTS.md#d54--an-element-outlives-its-referent-during-rollback).

The construction order in [Ramananandro et al.](https://gallium.inria.fr/~tramanan/cxx/)
suggests using completion of a subobject as the decision point.
N4861 [[except.ctor]/3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3)
requires reverse cleanup of completed elements. The pending element
has no complete-object destructor. For each completed element,
[[class.temporary]/6–7](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6)
and [[class.dtor]/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
require the extended referent through the destructor body.

[GuardOrder](Theseus/Sequencing.lean) splits the list at the first
array cleanup. Its newer prefix becomes the ordinary entries, the
array cleanup and then the marked entries, retaining order within each
group. The older suffix is unchanged. Structural rows share their root
array's action. A member array unwinds through its class. A dynamic
array uses the full-expression exception for new-initializers.
[ElementAttachment](Theseus/Cleanup.lean) uses a shared checked store
operation for recording the child, followed by independent order premises.
Following the Csem and Cexec separation above, the correspondence covers
faults as well as live states. `Rollback.preserves` proves both lists are
permutations with no change to blocks, bindings, marks or outer scopes.
Two more checks connect the cleanup lists to the store. A scalar can
own storage without a destructor. If the exit list is an order-preserving
projection of owners onto their cleanup actions and includes the array,
`Rollback.aligned` proves the reordered lists have the same relationship.
`orderGuard_filterMap` proves the general projection property, including
entries skipped by the projection. If the projection drops the guard
itself, it loses the boundary and this argument no longer applies.

`Memory.attachElement_commit` shows that the parent is still constructing
with its pending slot cleared and its prefix longer by one. The child
must be live in a distinct block. Only the two blocks can change.
Given a prior prefix disjoint from both blocks,
`ElementAttachment.cleanup` derives precisely one new cleanup at the
front of the old list from the inductive step premise. These are local
preservation statements. They assume the incoming store and list
properties described above. They do not prove global reachability
invariants or validate Clang's lifetime annotations.

## Can a full-expression annotation miss a binding?

Yes. [D41](DISAGREEMENTS.md#d41--same-type-aggregate-prvalues-lost-a-reference-member-lifetime)
shows why preserving Clang's materializations alone is insufficient.
The [cpp2v frontend](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
also motivates keeping declaration identity and implicit conversions.
N4861 [[dcl.init]/17.6.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.1)
and [[expr.cond]/7.1](https://timsong-cpp.github.io/cppwp/n4861/expr.cond#7.1)
determine the result object. Its reference fields can extend a temporary
even when a same-type cast intervenes.

[Binding.Path](Theseus/Binding.lean) relates the start and end of an
eligible sequence of operand edges. `path_iff` proves both directions
for folding the executable transition. A barrier precludes a path through
any suffix. `extends_iff` characterizes exactly which paths can end in
materialization. Translation supplies the edges, including the
reference qualification of a field by its declaration ID. This mapping
and Clang's type information remain trusted. The annotated expression
uses the existing marking and promotion rules. A kernel proof runs both
arms of a conditional in separate inputs.

## What if a reference chooses a local instead of a temporary?

The [cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
distinction between a glvalue and an implicit load matters here.
N4861 [[class.temporary]/6.3–6.8](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.3)
includes built-in subscripting, non-reference member access, qualifying
casts, glvalue conditionals and the glvalue right operand of a comma.
A [selected base](tests/glvalue_base.cpp) keeps the complete derived
object. A [pointer expression](tests/glvalue_zero_offset.cpp) can yield
the same address with no extension.

[ReferencePlan](Theseus/Cleanup.lean) gives separate rules for a
simple binding and a full-expression scope. The executable
`referenceCode` schedules evaluation, then commitment of the marks,
binding and cleanup. The returned glvalue never selects a root for
transfer. Named object initialization still transfers its destination.
Both use `moveSelected`. The independent `MarkedPromotion` relation
classifies each owner and cleanup occurrence. `marked_owners` fixes the
two resulting subsequences, and `unmarked_unchanged` proves the identity
case for a valid scope pair. [Kernel examples](Theseus/Examples.lean)
check a selected temporary, an ordinary alias and a call returning a
dangling reference. The mapping from Clang nodes to eligible edges
remains a frontend obligation. See [D43–D45](DISAGREEMENTS.md#d43--a-reference-can-select-an-existing-object).

## Which subobjects exist at a given point in construction?

[Ramananandro, Dos Reis and Leroy](https://gallium.inria.fr/~tramanan/cxx/)
connect resource management to the identity and construction order of
subobjects. Theseus keeps an owned path for each non-reference member.
The destination identity is available before a local's constructor
arguments run. The constructor uses that same identity for `this`.
Successful completion registers cleanup before argument temporaries die. Aggregate expressions run with the caller's receiver,
then omitted default initializers run with the destination's receiver.
See [class.base.init](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[dcl.init.aggr](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr) and
[class.dtor](https://timsong-cpp.github.io/cppwp/n4861/class.dtor).

For an array, a pending element already knows its canonical address.
Only the completed prefix participates in reverse destruction. Each element
initializer is evaluated separately, including a repeated initializer for
the suffix. `new[]` reserves dynamic storage with lexical rollback protection
until initialization succeeds. No list proportional to the bound is built.
See [expr.new](https://timsong-cpp.github.io/cppwp/n4861/expr.new) and
[except.ctor](https://timsong-cpp.github.io/cppwp/n4861/except.ctor).

For [a member array](examples/member_array_cleanup.cpp), the array itself
belongs to the enclosing object even while an element is being initialized.
Reserving that identity before evaluating any initializer allows later
expressions to read earlier elements. Attaching only completed elements
keeps failed construction separate from destruction of the completed prefix.
An implicit copy or move follows Clang's selected element constructor under
[class.copy.ctor](https://timsong-cpp.github.io/cppwp/n4861/class.copy.ctor).
The [memory notes](docs/Memory.md) explain the two ownership lemmas.

Clang's implicit array copy loop shares the source expression. Retaining
one source and reading its current element at each step allows a constructor
to modify a later source element. The extent affects execution fuel without
expanding the AST. For an elementwise scalar copy described by `ScalarCopies`,
`scalarCopy_steps` derives exactly one transition per item plus one for
completion. For class elements, `classCopy_pending` places the selected
constructor before the instruction that commits the element. This gives
a throwing copy the same prefix cleanup as direct construction under
[class.copy.ctor]/14 and [except.ctor]/3.

## Why separate allocation from initialization?

The sequencing in N4861 [[basic.scope.pdecl]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.scope.pdecl#1)
and [[basic.life]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1)
gives the name, address and value of an object different availability.
This also occurs inside a single aggregate. Following the distinction
between construction progress and subobject identity in
[Ramananandro, Dos Reis and Leroy, §3.3](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf),
we retain the allocation and its owner while changing its phase.
A separate completed prefix avoids allocating one record per scalar cell.

The [declaration rules](Theseus/Semantics.lean) reserve a location in
the active lexical scope or the initializer's temporary scope. The same
address flows to the `initLocal` continuation. `recordDestination` follows
only result-preserving wrappers and works for both named and member
destinations. Construction through a reference or materialization of
an unrelated temporary leaves that destination untouched.
`declaration_iff` and `initialization_iff` establish both directions
of the match between these inductive plans and the interpreter.
[Storage proofs](docs/Memory.md#local-checks) address properties that
the correspondence theorems alone cannot establish.

For aggregate default member initializers, changing the receiver must
preserve the surrounding cleanup boundary under
[[intro.execution]/3–5](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#3).
`defaults` installs the aggregate's `this`, then `endReceiver` removes
only that binding on normal or exceptional exit. A constructor's
mem-initializers remain separate full-expressions. Cleanup follows
completion order, which can differ from allocation order. See
[D26](DISAGREEMENTS.md#d26--clang-destroys-a-temporary-before-initializing-the-scalar),
[D28](DISAGREEMENTS.md#d28--a-default-member-initializer-destroyed-a-temporary-too-early)
and [D31](DISAGREEMENTS.md#d31--nested-aggregate-temporaries-finished-in-a-different-order-from-allocation).

### Assessment before storage reuse

[Sibling teardown](docs/Memory.md#when-does-subobject-storage-disappear)
now distinguishes an ended object with retained storage from a released
allocation. A pending array element also belongs to its array before
its constructor succeeds. [D33](DISAGREEMENTS.md#d33--an-address-remains-usable-during-sibling-teardown)
shows why storage ownership and destructor obligations differ.
The `ObjectEnd` relation and `objectEnd_iff` connect both transitions
to execution. The lifetime lemmas cover individual entries and release
of the owner's own address. Full ownership graph well-formedness and
release of all descendants have regression coverage, without a general
preservation theorem.

The declaration model originally assigned one lifetime to each storage
identity. To distinguish successive objects occupying the same bytes,
a placement model must retain storage extent,
alignment, deallocation authority and cv-qualification across object deaths,
and give successive objects distinct identities. It must also account for
the effects on old names, references and pointer tokens of transparent
replacement under [[basic.life]/8–10](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8).
A failed replacement must leave the former object dead and account
for any remaining implicit destructor obligation.

### When can an old pointer name a new object?

The first [replacement rules](Theseus/ObjectStorage.lean) separate the
coordinate used by a pointer from the generation of the live object.
[Ramananandro and collaborators](https://gallium.inria.fr/~tramanan/cxx/)
motivate tracking construction state separately from the path selecting
an object. Their class construction model does not decide which aliases
follow a new C++20 object. Here [[basic.life]/8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8)
allows each old alias to follow a new, complete, mutable `int` occupying
exactly the same storage. Restricting the first case to that type proves
the size and alignment requirements by construction on this target.

Following the [cpp2v translation boundary](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md),
the [frontend](docs/Frontend.md#what-reaches-lean-from-standard-headers)
checks the source type, lvalue and selected overloads before discarding
qualifiers. `IntSlot` separately requires a complete, named runtime
destination. `ScalarTransition` either ends the lifetime, reserves the
next generation or returns a located exclusion through the machine.
`initLocal` completes the replacement before the result pointer is pushed.
The two storage transitions preserve scopes and unrelated blocks.
The initializer between them can have effects of its own. The slot stays
under the original lexical cleanup throughout.

N4861 [[new.delete.placement]/1–3](https://timsong-cpp.github.io/cppwp/n4861/new.delete.placement)
returns the supplied storage. [[expr.new]/23](https://timsong-cpp.github.io/cppwp/n4861/expr.new#23)
sequences allocation before initialization. The exact reuse point was
clarified later in [CWG 2721](https://cplusplus.github.io/CWG/issues/2721.html).
We apply that defect resolution to the C++20 profile. Reuse occurs after
the allocator returns and before any part of the initializer runs.
Thus `::new (&x) int(x)` reads outside the old lifetime. A copy saved
before the expression remains usable.

### What if the placement initializer throws?

The [cpp2v reader](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
and [BRiCk](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-brick/README.md)
motivate preserving the typed initializer, including implicit casts.
Clang's child order does not specify execution order. The [placement
rules](Theseus/ObjectReplacement.lean) reserve the new generation before
evaluation, then use a pending commit instruction to distinguish success
from propagation. The success path stores the initializer value before
returning the pointer. On failure [[expr.new]/25,28](https://timsong-cpp.github.io/cppwp/n4861/expr.new#25)
requires the matching deallocation operation and continued propagation.
The reserved global [placement delete](https://timsong-cpp.github.io/cppwp/n4861/new.delete.placement#7)
has no effect. Cancellation records an empty slot without restoring its
old object or undoing other initializer effects.

As in the separation of rules and computation in [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
the inductive reservation and cancellation rules have separate executable
counterparts and equivalences. C++ requires an exceptional continuation
as well. [The nested proof](Theseus/PlacementUnwind.lean) handles a
prefix of distinct, reserved slots selected by the cleanup search. It
does not infer those hypotheses for every reachable state. A separate
model of stale aliases would be necessary before admitting nontransparent
replacement.

### Is a default-initialized replacement readable?

N4861 [[expr.new]/22.1](https://timsong-cpp.github.io/cppwp/n4861/expr.new#22.1)
and [[dcl.init]/7.3](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#7.3)
require default initialization when the new-initializer is absent.
For `int` this starts a lifetime without supplying a value.
[[basic.indet]/1–2](https://timsong-cpp.github.io/cppwp/n4861/basic.indet)
governs a subsequent read. [CWG 1997](https://cplusplus.github.io/CWG/issues/1997.html)
discusses whether a previous value could survive reuse. Under our
CWG 2721 interpretation it belongs to the ended object. We do not
generalize this choice to byte buffers or later editions.

Following the [typed translation boundary](docs/Frontend.md#what-reaches-lean-from-standard-headers),
the reader represents omission separately from an explicit zero.
The `Placement.vacuous` rule has no operand that can throw. It schedules
ordinary scalar initialization with the indeterminate marker and then
pushes the pointer. `placement_default` proves this three-step path from
successful reservation. `Memory.default_replacement_alias` proves that
an old binding can supply the first value without changing the generation.

### Which object does placement through a reference replace?

In [the conditional example](examples/placement_reference.cpp), `selected`
binds to `x` once and `alias` binds to the same object. Changing the flag
cannot redirect either reference to `y`. N4861
[[expr.cond]/1,5](https://timsong-cpp.github.io/cppwp/n4861/expr.cond#5)
selects one lvalue. [[dcl.init.ref]/2,5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#2)
fixes the binding. The pseudo-destructor ends the lifetime of the
designated scalar under [[expr.call]/5](https://timsong-cpp.github.io/cppwp/n4861/expr.call#5).
The reference has its own lifetime under
[[basic.life]/2](https://timsong-cpp.github.io/cppwp/n4861/basic.life#2).
Taking its referent's address during the gap requires no value read
under [[expr.unary.op]/3](https://timsong-cpp.github.io/cppwp/n4861/expr.unary.op#3)
and [[basic.life]/7–8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#7).

Following the [cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
separation of elaboration and semantics, the reader keeps the reference ID
and the typed lvalue initializer. This leaves any side effects in the
binding step. The [target rules](Theseus/ObjectStorage.lean) recover the
owning declaration from the selected block and check that its current
binding agrees on both block and index. `IntSlot` still requires the
owner. Only that ID enters the commit or cancellation continuation.
The existing proof for a prefix of distinct pending placements therefore
applies even when the source uses different references.

`selected_success_iff` characterizes success by the binding and a
successful owner transition. `Step.place_alias_iff` and
`Step.endInt_alias_iff` establish identical successor sets for identical
bindings, including on failure. `cancelPlacement_selected` proves a
retry through any still-bound alias reserves the next generation and
preserves other blocks. `leave_reference_replacement` covers a fresh
inner scope containing just the reference. With distinct declaration
IDs, leaving that scope after a successful integer replacement keeps
the new generation and value in the outer scope. This proof assumes
an immediate store after reservation. It does not constrain arbitrary
intervening expression effects.
The frontend's check that all candidate owners
are mutable, complete automatic integers remains outside the Lean proofs.

### Which destructor runs after class replacement?

In the [example](examples/class_replacement.cpp), the original destructor
appends 4. The first placement throws after initializing both fields.
The handler retries and the replacement destructor appends 2 at block
exit. The saved pointers to the object and its ordinary member designate
their replacements. The resulting log is 42.

**How does the store distinguish identities?**
[Ramananandro's object model](https://gallium.inria.fr/~tramanan/cxx/)
distinguishes subobject paths and construction states. For C++20 we
also need to distinguish successive objects at one path.
N4861 [[basic.life]/1,6–8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8)
permits transparent replacement of this complete object and its ordinary
corresponding fields. The [store](Theseus/ObjectStorage.lean) advances
their generations together and retains their addresses. Resetting a
reference member only clears its binding. The old referent can outlive
both generations. The [memory notes](docs/Memory.md#what-survives-replacement-of-a-complete-class-object)
give the transition table and exclusions.

**When does the new object become usable?**
The standard placement allocation function returns the supplied address
and its matching deallocation function leaves the storage intact
[[new.delete.placement]](https://timsong-cpp.github.io/cppwp/n4861/new.delete.placement).
We apply the [CWG 2721](https://cplusplus.github.io/CWG/issues/2721.html)
clarification to N4861 [[expr.new]/22–25](https://timsong-cpp.github.io/cppwp/n4861/expr.new#22).
Reuse precedes evaluation of every constructor argument. Construction
starts afterwards. Members become usable individually under the existing
[[class.cdtor]](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor)
rules. The constructor's normal return publishes the complete object.
Explicit destruction enters the destroying phase before running the body.
A second call on an ended object is UB under
[[class.dtor]/19](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#19).

**How does the original scope retain responsibility?**
N4861 [[basic.life]/9](https://timsong-cpp.github.io/cppwp/n4861/basic.life#9)
requires a suitable live object when the original nontrivial destructor
would run. Re-registering on replacement could reorder two automatic
variables. Keep the original exit and record the site of the most recent
retirement. There is no corresponding obligation here for a trivial
destructor. A placement that skips a live destructor runs no old body.
N4861 [basic.life]/5 also addresses dependence on the omitted effects.
The machine does not detect that dependence. Such programs are outside
the validation claim. The generated cases skip only effect-free calls.
[CWG 2523](https://cplusplus.github.io/CWG/issues/2523.html) has C++23
status and does not supply the rule for this profile.

Under [[except.ctor]/2–3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#2)
a failed constructor never earns a complete-object destructor. This
flat replacement proof excludes members requiring separate destructor
calls. An argument or constructor exception unwinds through the pending
commit. A throwing explicit destructor unwinds through its own
retirement instruction.
Either way the machine retires the fields and resumes propagation. A
handler inside the scope can reconstruct the object. One outside it
cannot bypass the [earlier implicit call](tests/class_owed_unwind.cpp).

**Which parts are checked?**
Following the distinction in [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
[inductive rules](Theseus/ObjectReplacement.lean) select a checked target
and distinguish a fresh constructor, a replacement, and failure.
The interpreter searches the store and edits its block array by index.
The equivalences cover invalid transitions and stale continuations.
[Machine proofs](Theseus/ClassLifetime.lean) cover both execution policies.
Given the corresponding phase and slot, they establish reservation,
publication and two-step exceptional retirement at either guard.
`class_retirement_due` derives a pending implicit call from the original
registration. It assumes that the retained block and scope suffix survive
until cleanup. This is a local theorem about the call if reached.
It does not prove arbitrary constructor termination or global store validity.

The [BRiCk](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-brick/README.md)
and [cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
translation boundary raises a practical question about declaration identity.
Separately filtered Clang dumps cannot share declaration IDs. One dump
now supplies the record definitions, constructor arguments, destructor
selection and uses in `main` for the [restricted header route](docs/Frontend.md#what-reaches-lean-from-standard-headers).
Clang, source recognition, overload selection, qualification checks and
AST translation remain outside the proof.

### Which subobjects survive a replacement?

The [nested example](examples/class_member_replacement.cpp) keeps a pointer
to an integer three members below its owner. Allocating fresh blocks as
each constructor runs would strand that pointer. Following the subobject
paths in [Ramananandro's object model](https://gallium.inria.fr/~tramanan/cxx/),
we distinguish containment from reference binding. N4861
[[basic.life]/8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8)
applies transparent replacement recursively to corresponding ordinary
subobjects. Keep the whole checked tree of storage and advance each
generation on reservation. The [tree rules](Theseus/ObjectStorage.lean) check
an ordered, duplicate-free list of descendants independently of phase.
[Reentry](Theseus/MemberReentry.lean) reuses existing fields. References
start unbound. Their former targets receive no update through that edge.

**Who owns cleanup after a throw?** Under
[[class.base.init]/13](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#13),
[[class.dtor]/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
and [[except.ctor]/3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3),
completion transfers a child's cleanup to the enclosing object. A failed
nondelegating constructor leaves the completed prefix to be destroyed.
A failed explicit destructor body still leaves the members to be destroyed.
Following [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
[the inductive plan](Theseus/Cleanup.lean) pushes one action per
eligible field while the interpreter filters a reversed list. Their
equivalence includes skipped references, reserved slots and ended members.
A retaining guard follows the list exactly once. Its separate unwind
continuation prevents repeating a destructor when a child throws.

**What does Clang need to preserve?** The typed translation boundary in
[BRiCk](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-brick/README.md)
and [cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md)
motivates retaining the selected destructor and exception specification
even for an empty implicit body. A nontrivial child can make its owner
nontrivial and its destructor potentially throwing
[[except.spec]/8](https://timsong-cpp.github.io/cppwp/n4861/except.spec#8).
A deleted defaulted function has no callable body. The [reader](docs/Frontend.md)
excludes it from executable definitions and still relies on Clang to reject
any use that selects it. See [the overload control](examples/deleted_default.cpp).

**Proof boundary.** [Tree preservation](Theseus/TreeInvariants.lean)
covers reservation, publication, retirement and retry at all admitted
depths. [Step theorems](Theseus/NestedLifetime.lean) establish entry into
cleanup and resumption after it. These are local results with explicit
phase and ownership hypotheses. The exchange result below requires distinct
checked complete owners. Direct member
placement, arrays inside replaced objects, bases, overlapping members,
and general pointer provenance remain separate problems.

### Which scope owns a class selected through a reference?

In [the reference example](examples/class_reference.cpp), `chosen` binds
to `x` once. Changing the condition cannot redirect it to `y`. A shorter
lived reference selects `x` for destruction and a throwing constructor.
Its scope disappears during unwinding. The handler uses `chosen` to
reconstruct `x`. The original block still destroys `y` before `x`.

The same binding decision applies to scalars and classes under N4861
[[expr.type]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.type#1),
[[dcl.init.ref]/2,5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#2)
and [[expr.cond]/1,5](https://timsong-cpp.github.io/cppwp/n4861/expr.cond#5).
The [shared rule](Theseus/ObjectStorage.lean) recovers the original
declaration from the selected storage. Both names must designate exactly
the same block and index. The [class rule](Theseus/ObjectStorage.lean)
independently requires a matching binding and an eligible owner slot.
Only the owner enters a pending commit or retirement. Selection needs
no value read during the lifetime gap. After transparent replacement,
[[basic.life]/8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8)
permits the old names to designate the new object.

[The alias theorems](Theseus/ClassAlias.lean) prove equal successor sets
for equal bindings under either policy, retry through a second alias,
and preservation of the owner when a reference-only scope ends.
`ClassSlot.coordinate` recovers the parent of each ordinary member from
its checked storage metadata. For distinct complete objects that gives
disjoint fields. `ClassTransition.other_target` preserves the other
target, its root and its ordinary fields through any one lifetime change.
It makes no assumption that arbitrary constructor code leaves them alone.

A [nested placement on another owner](tests/class_reference_nested.cpp)
can therefore finish while the first is pending. A [second reservation
on the same slot](tests/class_reference_pending.cpp) is outside the
model. Reading through a [different alias during reuse](tests/class_reference_gap.cpp)
is UB. The frontend restricts all candidate referents before discarding
source qualifiers. This check and Clang's binding resolution remain
outside the machine proofs.

### When can two replacements exchange order?

The [order example](examples/class_order.cpp) first places independent
values 4 and 2. Both orders give 42. It then replaces each object with
one more than its peer's current value. The two orders now give 34 or
65. Separate storage suffices for reordering the lifetime changes
themselves. Reordering whole initializers also requires reasoning about
their reads and writes.

N4861 [[expr.call]/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
sequences each parameter initialization as a unit relative to the
others. [[dcl.init.list]/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4)
orders clauses in braces. Following the separation between possible
steps in [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and execution in [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
we ask whether independent memory updates agree, leaving both source
orders available to the existing exploration rules.

The [independence proof](Theseus/ClassIndependence.lean) starts from
two checked, distinct complete objects. Each ordinary member identifies
one parent by its stored coordinate. This gives disjoint sets of blocks
to edit, even if both classes contain references to the same third object.
One successful edit preserves the other object's phase and eligibility.
Two enabled edits form a commuting square. Conversely, if the second
edit succeeded after the first, it could not have been rejected for
its phase beforehand. This gives the exchange law from success in just
one order.

`ClassPath` composes these edits on one checked slot. Its equivalence
to the total `runClassPath` and the exchange law for finite paths
yield `runClassPath_commute`. Starting from two valid slots, exchanging
the paths preserves the exact final store or the same primitive phase
error. Locations are attached separately at the instruction level.
This proof harness never schedules arbitrary constructor code, writes
to fields or evaluates operands. The CLI continues to use the normal
small steps. The same-slot negative case in [the memory guards](tests/memory.lean)
illustrates why the distinctness condition matters.

In the [copy control](tests/class_copy_order.cpp) each initializer
copies its peer's current field. `Examples.classCopyOrder_iff` uses
the bounded explorer's completeness certificate to prove that the
corresponding typed program has precisely the relational outcomes
7 and 42. The theorem concerns the handwritten AST. The comparison
to the source and to the two compilers is a separate test.

### What changes for a tree of class members?

The [nested order example](examples/tree_order.cpp) saves a pointer and
a reference three fields below two roots. We need to know whether changing
either lifetime can change storage or pending cleanup belonging to the
other. Following the containment paths in [Ramananandro's object model](https://gallium.inria.fr/~tramanan/cxx/),
[the separation proof](Theseus/TreeSeparation.lean) recovers the parent
of every owned member from its stored position. Moving to a parent
strictly decreases the allocation index. A common descendant therefore
implies a common automatic root, even if the owners were allocated in
interleaved order. A reference binding alone contributes no owned block.

[LocalEdit](Theseus/LocalEdit.lean) specifies how to replay a change on a
store with the same scopes and the same blocks in the chosen region. A
successful replay agrees inside and preserves every block outside.
A rejected replay produces the same diagnostic. Sequencing preserves this
property if the second edit is local at every successful intermediate
store. Both [scalar-field paths](Theseus/FlatEdit.lean) and [nested paths](Theseus/TreeLocal.lean)
satisfy the specification. [The instruction proofs](Theseus/TreeSteps.lean)
connect reservation and publication to a one-action path. They also
preserve aliases into a distinct tree.

[The exchange law](Theseus/TreeExchange.lean) identifies the precise
exception to equality. Success in either order implies the same final
store in the other order. One independently failing path determines
the error in both orders. If both independently fail, each ordering
reports its own first error. For example, publishing an uninitialized
tree can fail its descendant check while publishing a live peer fails
the phase check. [The memory tests](tests/memory.lean) exercise this
distinction. It concerns primitive diagnostics before attaching source
locations. These artificial failing paths make no claim about the
behavior of a well-formed C++ program.

The source-level [nested copy controls](DISAGREEMENTS.md#d67--argument-order-through-a-deep-member)
exercise reads outside the lifetime operation. The explorer proves the
exact relational outcomes of the two reduced ASTs, with both orders
for parentheses and only the first for braces.

## What starts the lifetime of a union member?

How can the same storage keep its owner and acquire a different scalar
member? [BRiCk's union layout discussion](https://skylabsai.github.io/BRiCk/object_layout.html#reasoning-about-the-layout-of-a-union-in-memory)
separates the selected variant from the storage for the union.
[Ramananandro's construction model](https://gallium.inria.fr/~tramanan/cxx/)
also motivates keeping lifetime transitions separate from ownership.
For the [supported scalar unions](docs/Frontend.md#how-are-union-members-selected)
the observable state fits in one block. Its owner identity stays fixed.
[UnionData](Theseus/Memory.lean) holds at most one field declaration
ID and integer value, plus a generation for successive member lifetimes.
Even two fields of identical type have distinct IDs. The machine never
assigns them adjacent addresses or exposes the underlying bytes.

The owner name is installed before evaluating a list initializer.
Ordinary default initialization starts no member. With no default member
initializer, empty braces initialize the first field from an empty list
under N4861 [[dcl.init.aggr]/5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#5).
[UnionPlan](Theseus/Unions.lean) places the commit after the operand and
before temporary destruction. A direct scalar assignment computes its
right operand first, resolves the left owner and only then starts a new
member if necessary. The implicit lifetime start immediately precedes
the store under [[class.union]/6](https://timsong-cpp.github.io/cppwp/n4861/class.union#6)
and [[expr.ass]/1](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1).
The two actions share a transition because no expression can observe a
point between them in this subset. A [throw before the commit](tests/union_throw.cpp)
leaves the previous member active. A [throw from cleanup](tests/union_cleanup.cpp)
observes the completed change.

`UnionData.Read` and `Store` give independent rules for selection and
replacement. `unionDeclaration_iff`, `unionPlan_iff`, `unionLoad_iff` and
`unionCommit_iff` connect them to the machine. The lookup primitive is
shared. Typed scalar operands and absence of escaping designators depend
on translation. The proof covers neither reinterpretation of bytes nor
old pointers across a member change. [Memory invariants](docs/Memory.md#which-union-member-can-be-read)
give the precise statements.

## Does a parenthesized aggregate use constructor argument order?

No. N4861 [[dcl.init]/17.6.2](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.2)
first tries constructors. When no constructor is viable and the
aggregate rule applies, each element's initialization is sequenced
before the next one. The [aggregate](tests/paren_order.cpp) therefore
has one result. The [constructor](tests/paren_ctor.cpp) permits two.
Following [BRiCk](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-brick/README.md)
and [cpp2v](https://github.com/SkyLabsAI/BRiCk/blob/main/rocq-skylabs-cpp2v/README.md),
the translator retains the typed conversions and selected constructor.
A separate aggregate node preserves its source form. Both kinds of
aggregate have an ordered prefix. Their implicit tails can differ even
for the same class and prefix length. [D46](DISAGREEMENTS.md#d46--an-omitted-class-element-in-a-parenthesized-aggregate)
makes that difference observable.

As in the [construction model](https://gallium.inria.fr/~tramanan/cxx/),
each direct base or field has a destination before its initializer
runs. [Elements](Theseus/Initialization.lean) consumes a field and a clause
together. The executable code instead zips the two lists. `elements_iff`
proves equivalence including the bound, and `Elements.count` rules out
loss or duplication in the scheduled prefix. `AggregateInit` requires the
suffix to name exactly the remaining fields in order. `aggregateInit_iff`
also covers malformed plans and errors from the shared reservation
primitive. `aggregate_successors` proves there is a single successor
at this point for every arity budget. Calls inside each element retain
their own choices. As with [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
the execution proof depends on the abstract operations. It cannot
verify Clang's overload resolution or the origin of a default expression.

Under [[class.temporary]/6.10](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.10)
a directly supplied parenthesized reference element stops extension.
The exception is local to that class. `Binding.paren_reference` excludes
every suffix after this edge. `Binding.nested_braces` retains a path
through a by-value field to a braced reference in the next object.
See [D47–D49](DISAGREEMENTS.md#d47--a-braced-subobject-inside-a-parenthesized-aggregate)
for the interpretation and an unresolved default-member case.

The array rule in [[dcl.init]/17.5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.5)
specifies a copy-initialized prefix and value-initialized remainder.
We explicitly apply [CWG 2708](https://cplusplus.github.io/CWG/issues/2708.html)
as a C++20 defect resolution. It removes the conflicting single-expression
restriction on arrays in N4861 /14. The reader still requires a typed
array initializer and uses the same independent local declaration rules
for both forms.

## What does a declaration without an initializer do?

N4861 [[basic.scope.pdecl]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.scope.pdecl#1)
places the name before the initializer. [[dcl.init]/7.2–3](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#7.2)
applies default initialization to each array element and supplies no
value for these scalar types. Under [[basic.life]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1)
even vacuous completion begins a lifetime. An [indeterminate read](https://timsong-cpp.github.io/cppwp/n4861/basic.indet#2)
is a separate fault from using a future element too early.

We use the construction-state distinction from the [C++ object
study](https://gallium.inria.fr/~tramanan/cxx/) for scalar cells too.
Every automatic scalar, including a pointer, now uses the same
`reserveLocal` and `initLocal` operations as an initialized declaration.
A rank-one scalar array starts directly in the constructing phase with
zero completed cells. Omission completes all cells with the indeterminate
marker. An empty list completes them with the element type's zero.
A repeated suffix fill on a live automatic object would overwrite
existing values. It now requires the exact pending prefix.

Following [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
[the rules](Theseus/Initialization.lean) distinguish both successful
paths, malformed declarations and reservation failure. The executable
branch selects a shape and handles memory errors separately.
[`DefaultDeclaration.completes`](Theseus/DefaultLifetime.lean) assumes
a nonempty block table containing the reserved null index and a
successful first step. It derives completion, including the existence of
the second step, in either policy. Any in-bounds cell admits a first
ordinary write. The proof treats one scalar as one cell for this property.
Array and scalar storage remain distinct for pointer and reuse checks.
The proof exposes both the step from the reserved state and the
two-step execution from the declaration. No evaluation intervenes. Arrays of rows and class construction have their own rules.

## When is an automatic array element usable?

[Ramananandro, Dos Reis and Leroy, §3.3](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf)
track the construction state of a field separately from its contents.
An automatic `int a[2];` needs both elements to be writable even though
neither has a value. In `int a[2]{40, a[0]+2};` only the first element
is accessible while the second initializer runs. A single indeterminate
marker cannot distinguish these cases. For built-in arrays the element
order in N4861 [[dcl.init.aggr]/6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6)
allows one completed-prefix count per scalar row. The omitted suffix
is initialized by one sparse update after the explicit clauses finish.

The reader recognizes a local's declaration ID even in its own initializer.
`arrayDecl` binds this invocation's storage before evaluating any clause,
which keeps recursion and lifetime extension independent. Under
[[basic.life]/6–7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#6)
an in-bounds glvalue may designate storage without accessing the value.
For a class element the slot can therefore be named before its constructor
runs. Member selection and calls still require the receiver. See
[D23–D25](DISAGREEMENTS.md#d23--an-inferred-array-bound-was-lost-inside-its-initializer).

What should the transition proof establish before the first clause?
Following the distinction between rules and executable choices in
[CompCert Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html),
[the local array rules](Theseus/Initialization.lean) distinguish setup
in the current scope from a full-expression scope, then select scalar
stores, a class element loop or a row pass. The proofs cover both
directions, including failed reservations and rejected bounds.
`ArrayDeclaration.bound` establishes a name-to-location binding on
every live successor. `ScalarItems.ordered` gives the index of each
store and of the suffix fill. Storage reservation and the individual
stores remain memory primitives. These results assume the frontend
selected the correct array type and do not imply successful completion
of an element initializer.

How much of this order is guaranteed at the actual store? The
`ScalarStore` rule consumes the value supplied by the clause and keeps
the continuation on success. An empty operand stack or a failed store
produces a located diagnostic. [The prefix proofs](Theseus/ScalarPrefix.lean)
show that an in-bounds store in a block with a tracked prefix can
continue precisely at the first unfinished index. On a constructing
block, it changes that cell and increments the prefix. All earlier
reads are preserved, including any indeterminate-value faults.
Every later in-bounds cell still rejects access. The premises concern
memory **after** evaluating the clause, which can itself assign to
an earlier element. This distinction avoids assuming initializer purity.
Default declarations use the separate vacuous completion rule.

## Where does a row end?

For [multidimensional fields](examples/matrix.cpp), the selection paths
in [Ramananandro, Dos Reis and Leroy, §3.2](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf)
give each array subobject a stable identity. N4861
[[dcl.array]/6–9](https://timsong-cpp.github.io/cppwp/n4861/dcl.array#6)
makes the rows contiguous. Flattening every index into a single scalar
offset would let a pointer step beyond its own row. Instead, the store
multiplies extents for layout, then gives each row its own bounds and
position. A row address selects the enclosing array slot. Decay selects
the row's first element. Equality uses represented positions under
[[expr.eq]/3](https://timsong-cpp.github.io/cppwp/n4861/expr.eq#3), while
[[expr.add]/4–5](https://timsong-cpp.github.io/cppwp/n4861/expr.add#4)
keeps subtraction and pointer arithmetic within one array.

Row reservation runs before user initializers and consumes fuel. For
rank two, `buildRows_steps` derives one step per row and a final transition.
Each row of class objects tracks its own completed prefix. The parent
visits rows in reverse order, including empty rows without destructor
calls. `Memory.row_cleanup` locates the interrupted row between the
later and earlier rows. [The failing example](examples/matrix_cleanup.cpp)
tests the resulting order independently of the normal destructor path.

## Which bound controls a dynamic array?

For `new int[n][3]{{2}}`, Clang can describe the one explicit row
as an array of extent one. Under N4861
[[expr.new]](https://timsong-cpp.github.io/cppwp/n4861/expr.new) the
separately evaluated bound controls allocation. Theseus checks the
row type and consumes the bound once, then builds the same row tree as
for a [local matrix](examples/local_matrix.cpp). `defaultRows_steps`
proves that plain scalar default initialization performs no additional
stores between row setup and the completion instruction. A list or
value initializer runs each row's initializer before ownership transfer.
The kernel checks both [dynamic suffix initialization](Theseus/Examples.lean)
and lifetime extension of a materialized scalar array. See D21 and D22
in [the investigation log](DISAGREEMENTS.md).

### Does an array of zero rows need a filler?

No element is initialized for a valid zero outer bound under N4861
[[expr.new]/9](https://timsong-cpp.github.io/cppwp/n4861/expr.new#9).
Clang can omit the entire row filler in [this case](examples/empty_rows.cpp).
Manufacturing an initializer would introduce a fictitious first element.
Following the typed AST decision above, we keep the optional expression.
`CompositeStart.empty` goes from a successful reservation directly to
the completion instruction. For a positive bound, `ArrayRoute` shares
the row and element rules with local declarations. A missing class row
initializer still fails there. `compositeStart_iff` proves both directions
after the shared reservation primitive. `Examples.emptyRows42` checks
the subsequent publication and deletion. This does not license zero
bounds on automatic arrays or relax translation-time constructor checks.

## What can run before an array bound fails?

In [the scalar example](examples/heap_prefix.cpp), `n++` yields three
and the first initializer sees four. Evaluating all expressions and
then allocating would also run an initializer when the bound is invalid.
Following the [Csem](https://compcert.org/doc/html/compcert.cfrontend.Csem.html)
and [Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html)
distinction between a rule and its implementation, [ArrayBound](Theseus/Initialization.lean)
classifies the result of the bound before any initializer enters the
continuation. `ArrayBound.short` rules out allocation for a negative
length or an explicit prefix longer than the array. `short_array_throws`
derives the exceptional successor when exception storage is available
outside constant evaluation. The equivalences for `ArrayBound`,
`LengthFailure`, `BeginAllocation` and `PublishArray` cover both successful
and failing premises. Typed request classification and store primitives
are shared. The rules do not use the interpreter's dispatcher.

N4861 [[expr.new]/9](https://timsong-cpp.github.io/cppwp/n4861/expr.new#9)
tests negativity before conversion to `size_t`. The
[typed frontend](docs/Frontend.md#how-do-member-defaults-and-heap-construction-change-initialization)
preserves intervening conversions following the cpp2v approach discussed
above. Paragraph 9.4 names braces. We also apply
[CWG 3011](https://cplusplus.github.io/CWG/issues/3011.html), accepted
as a defect resolution in November 2025, to parenthesized lists. Compare
[D50 and D51](DISAGREEMENTS.md#d50--an-invalid-length-precedes-the-initializer).
Clang checks constant bounds and the constraints on hypothetical elements.
The ordinary throwing form uses a fresh opaque
`std::bad_array_new_length` exception with catch-all and rethrow support.
The model does not supply the standard exception hierarchy or payload.
The abstract bounds on counts and identities are resource limits.
Exceeding them reports unsupported. There is no target byte limit model,
general allocation failure, custom allocator or nonthrowing form here.

Under [[expr.new]/22–25](https://timsong-cpp.github.io/cppwp/n4861/expr.new#22)
and [[except.ctor]/2–3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#2),
allocation precedes initialization and failure triggers cleanup. As in
the subobject work of [Ramananandro et al.](https://gallium.inria.fr/~tramanan/cxx/),
the destination has an identity before it owns completed elements.
For a scalar list, reservation, ordered writes, sparse suffix initialization
and release of rollback ownership are separate operations. A plain
`new int[n]` has vacuous initialization and indeterminate cells.
The [memory lemmas](docs/Memory.md#how-does-an-array-acquire-and-release-its-elements)
are conditional on successful primitive operations and the current owner.
They establish no invariant over arbitrary intervening programs.

## When is a nested object already zero?

For [value-initialization](examples/zero_init.cpp), N4861
[[dcl.init]/6–8](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#6)
requires a preliminary zero when the selected default constructor is
neither user-provided nor deleted. That zero belongs to the destination,
including its owned subobjects. It can be observed even in a user-provided
inner constructor. The store records this fact on class and array blocks,
installs typed zeros when it reserves their scalar storage and leaves
reference slots unbound. It does not write zeros after a constructor runs.
The model has no byte-level padding representation.

A class member, base or element inherits its destination's initial state.
Constructor locals, independent temporaries and reference targets do not.
When Clang omits a trivial constructor body, the machine schedules only
the class subobjects required for a live object hierarchy. Repeating an
array element still consumes fuel. The result-object search looks through
transparent wrappers while leaving them in the continuation. The proofs
and regressions check both propagation and isolation. See D18–D20 in
[the investigation log](DISAGREEMENTS.md).

## What survives a throw?

The question is when an exception acquires independent storage and which
cleanup owns it. N4861 [[except.throw]/3–5](https://timsong-cpp.github.io/cppwp/n4861/except.throw#3)
requires copy-initialization, and [[dcl.init]/17.6.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#17.6.1)
makes the same-type prvalue initialize the result object directly.
An integer receives a fresh allocation. A supported [class exception](examples/class_exception.cpp)
uses the completed result, preserving `this`, the fields and their
addresses. The same transfer primitive moves a completed scalar
new-expression's class result to the heap. A failed constructor never
registers the result and cannot transfer it.

`ThrowValue` and `HandlerExit` are inductive relations with separate
executable definitions. `throwValue_iff` and `handlerExit_iff` prove
correspondence both ways. `held_iff` describes an outer handler or
pending propagation with the same location. A bare rethrow keeps that
identity. A different throw crossing a handler suspends propagation
to clean up its old exception. The last handler runs the class destructor
after the parameter scope exits. The old marker is absent from that
destructor's continuation. A pending return, break or continue pauses
there, leaving surrounding handlers available if the destructor throws.
The [return example](tests/exception_return.cpp) and the kernel theorem
`exceptionReturn42` exercise that case. The proof covers each transition
and these examples. It does not establish global uniqueness of cleanup
for every reachable ownership graph.

The handler marker saves the operand stack, so a throw
from an argument cannot leak already-evaluated operands into the handler.
Pending construction markers unwind completed children without invoking the
unfinished owner's destructor. Cleanup can execute user code and handle a
nested exception. An exception that escapes such cleanup during unwinding,
crosses a non-throwing function boundary, or has no matching handler produces
a separate termination outcome. For a missing handler or a non-throwing
boundary we choose to unwind to that boundary. A second exception escaping
destruction during unwinding has a stricter rule. N4861 [except.terminate]/2
requires stopping before further unwinding. A late stop could run an
[earlier sibling](tests/class_cleanup_sibling.cpp) and mask termination with
a spurious fault. The [search](Theseus/Unwinding.lean) therefore
checks the continuation when an exception object is ready, before the
next cleanup. The relation traverses frames inductively. The executable
finds the first suspended exception, matching handler or non-throwing
boundary. [Theorems](Theseus/UnwindBoundary.lean) cover a clear prefix,
handler interception, a fresh throw, rethrow and invalid array length.
Custom termination handlers, exception pointers and the platform unwinder
are outside the model.
See [except.throw](https://timsong-cpp.github.io/cppwp/n4861/except.throw),
[except.handle](https://timsong-cpp.github.io/cppwp/n4861/except.handle) and
[except.terminate](https://timsong-cpp.github.io/cppwp/n4861/except.terminate).

### When can an argument temporary interrupt construction?

A member constructor may have returned before a temporary at the end of
its initializer throws. Under our reading of N4861
[[intro.execution]/5](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#5),
[[class.base.init]/7](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#7)
and [[class.temporary]/4](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#4),
the member is already constructed when that final cleanup starts.
[The adoption proofs](Theseus/MemberRollback.lean) place its cleanup
ahead of earlier completed members in ordinary and replacement construction.
They require that intervening code preserve the relevant blocks. Two
kernel-checked witnesses establish the model's answer to the
[reduced cases](DISAGREEMENTS.md#d65--a-temporary-throws-after-construction).
The disagreement about completion remains open. The proofs establish
the consequences of this interpretation inside Theseus.

## Which class supplies a virtual call?

The construction study above distinguishes a subobject's identity from the
class governing dispatch during construction. A nonvirtual edge chooses a
slot in its immediate parent. A virtual edge goes to the single shared slot
in the most-derived object. The most-derived constructor alone evaluates
virtual base initializers, in depth-first left-to-right order. Each member
object and array element has its own inheritance root. Neither offsets nor
a concrete vtable representation are needed for this choice.
See [class.mi](https://timsong-cpp.github.io/cppwp/n4861/class.mi) and
[conv.ptr](https://timsong-cpp.github.io/cppwp/n4861/conv.ptr).

An upcast needs a separate lifetime check under
[[class.cdtor]/3](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#3).
`Memory.baseCast` projects an address, including the address of a pending
direct base. For a virtual step, `RequiredBase` specifies which other
paths must already be active. The [inductive conversion](Theseus/Semantics.lean)
requires evidence for each such path or a witness to failure.
`baseRequirements_iff` and `baseConversion_iff` connect these judgments
to the [executable checks](Theseus/Dispatch.lean). The proofs assume
Clang's unambiguous path selection, a complete transitive list of virtual
bases, and an acyclic class hierarchy. The number of record definitions
bounds the length of each static path. General ABI layout and the
correctness of Clang's hierarchy extraction are outside these results.

For an unqualified call, the nearest unfinished constructor or destructor
of that root supplies the active class. Outside those phases the complete
object supplies it. [Dispatch.lean](Theseus/Dispatch.lean) finds paths from
that receiver to the static subobject and chooses an overriding declaration
that dominates the other candidates. This adjusts the receiver as well as
the callee. Explicit qualification bypasses dispatch. A virtual destructor
permits deletion via a base pointer. See
[class.cdtor](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor),
[class.virtual](https://timsong-cpp.github.io/cppwp/n4861/class.virtual) and
[expr.delete](https://timsong-cpp.github.io/cppwp/n4861/expr.delete).

## Which floating-point facts are target choices?

[Float.lean](Theseus/Float.lean) represents binary32 and binary64 values by
their exact bits. Integer ratios avoid silently using a host floating-point
mode. The target rounds to nearest, with ties to even, retains subnormals
and uses no contraction. Native floating tests pass `-ffp-contract=off`.
`roundEven_error`, `roundEven_tie` and `ofRatio_exact` establish the
rounding bound, tie parity and reconstruction of finite bit patterns.
The [format notes](docs/Float.md) explain the handling of signed zero,
NaNs, out-of-range conversion and unsupported arithmetic.

## What happens at translation time?

Clang selects concrete function template specializations. The frontend
retains the mangled declaration identity and the substituted parameter
types. A `specialization` transition enters the ordinary call rules, so
the distinction between `T` and `T&` remains visible to binding. Template
deduction and dependent lookup belong to the frontend under
[temp.inst](https://timsong-cpp.github.io/cppwp/n4861/temp.inst).

A scalar constant initializer executes as a separate Lean evaluation in
a private store. It can read earlier constant objects and mutate objects
created within that evaluation. A stored allocation boundary rejects
writes through aliases to earlier objects. Calls require a listed
`constexpr` definition. A throw or surviving dynamic allocation prevents
a constant result. Only the scalar result returns to the surrounding
store. The phase query and runtime call share one function body.
This models evaluation on demand at the declaration. Clang checks
ill-formed programs, including required constant expressions in unexecuted
branches. This fragment covers selected rules of
[expr.const](https://timsong-cpp.github.io/cppwp/n4861/expr.const).
See [the supported constant contexts](docs/Frontend.md).

## Which multi-unit and library effects are modeled?

[Module linking](docs/Modules.md) resolves names across one interface and
one importer. Dump IDs are distinct per unit, including function identities
with internal linkage. Clang checks reachability. Lean installs globals
before running ordered dynamic initializers and verifies that the interface
initializes before the importer.

For [std::array](examples/standard_array.cpp), each supported live
`std::array<int,N>` owns exactly N contiguous integers with positive N.
Subscript returns the selected element's glvalue and diagnoses an index
outside the range. A range loop evaluates the array once and visits each
element in ascending order. A by-value iteration variable owns a copy and
a reference binds the same element. Scope exit, break, continue and return
reuse the ordinary cleanup rules. An escaped pointer has the lifetime of
the owning array. This contract is based on
[array.overview](https://timsong-cpp.github.io/cppwp/n4861/array.overview),
[sequence.reqmts](https://timsong-cpp.github.io/cppwp/n4861/sequence.reqmts) and
[stmt.ranged](https://timsong-cpp.github.io/cppwp/n4861/stmt.ranged).

For [message passing](docs/Concurrency.md), the frontend recognizes a checked
pair of thread bodies, flag operations and joins. `MP.Permitted` specifies
possible observations through an event graph. `MP.eval_iff` relates the
executable choice to that predicate. `MP.release_acquire_outcomes` and
`MP.relaxed_outcomes` check the complete result sets for this one pattern.
The machine applies the joined results in a single transition. Successful
thread creation and the library contracts are assumptions.

## How can tests challenge the specification?

The [Ephyra README](https://github.com/datadog-labs/ephyra) and
[STARTUP guide](https://github.com/datadog-labs/ephyra/blob/main/STARTUP.md)
describe checking generators and shrinkers separately and replaying a
specific search point. The Rust crate generates small parameters and
operation lists, then renders them as well-typed programs. Shrinking the
parameters preserves loop bounds, arithmetic bounds and valid lifetimes.
Independent Rust calculations predict a small result or an allowed set.
An unexpected Lean result can therefore fail even if the compilers agree.
For [selected finite choices](fuzz/README.md#exact-sets-of-outcomes) the
harness also requires complete exploration and exact equality of sets.
Each native result only needs to belong to the independent allowed set.
The harness uses failure signatures to keep different templates separate.
UB checks use the Lean diagnostic alone. The investigation log preserves
minimized sources independently of local Ephyra caches.

The [concrete Lean examples](Theseus/Examples.lean) use kernel reduction
and `initial_sound` to check literal, alias, nested member, array, member-array initialization and failure, rethrow
virtual call, float, constant, module, array-iteration and message-passing
outcomes on hand-built ASTs. The
[choice tests](tests/Choices.lean) derive both postfix argument outcomes
from the same call state. The full CLI examples exercise Clang translation
separately. No theorem asserts equality of a hand-built AST and Clang's output.

### How can a bounded result certify a lifetime history?

The [collision in D70](DISAGREEMENTS.md#d70--a-checksum-could-hide-a-missing-destructor)
makes equality of final counters inadequate even for four objects. The
[oracle](fuzz/tests/differential/trace_check.rs) puts an independent
expected word in the synthetic program. Each emitted event checks one
row of three integer columns. A mismatch or an event beyond the end
permanently rejects the history. Acceptance requires the exact length.
This permits a single bit of output without compressing the event word
into an integer. Storage is bounded by the fixture, including an unused
physical row for a logical length of zero.

[TraceCheck](Theseus/TraceCheck.lean) specifies acceptance by equality
of lists. `finish_feed_iff` characterizes **any** continuation from a
bounded cursor, including one with an earlier error. `feed_bound` proves
saturation and exactly when overflow is set. For a source still producing
events, `clean_iff` gives precisely prefix membership.
`permanent_rejection_iff` shows that exactly the prefixes with an error
have no accepting continuation. This distinguishes a pending destructor
from one missing at the end of observation. `columns_iff` establishes
the same specification for comparison of kind codes, slots and
generations separately. The mutation theorems quantify over arbitrary
surrounding events. An obsolete generation fails even when the storage
slot, kind and length all match.

The fixture author supplies the word. For an array, use element order
under [dcl.init.aggr](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr),
reverse completed construction under
[except.ctor](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3),
and [class.dtor](https://timsong-cpp.github.io/cppwp/n4861/class.dtor)
and [expr.delete](https://timsong-cpp.github.io/cppwp/n4861/expr.delete)
for normal destruction. In the omitted-element local test the throwing
constructor recovers the log from the already live preceding element.
The two elements share an inner array, the failure is always at column
one, and the computation never crosses a row boundary
([expr.add](https://timsong-cpp.github.io/cppwp/n4861/expr.add#4),
[class.cdtor](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor)).
The repair fixture explicitly destroys generation one. Generation two
throws, and a fresh same-type complete object occupies exactly the
non-const automatic object's storage before scope exit
([basic.life](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8)).
The expected final destructor belongs to generation three.

An entry marks constructor body entry, after member initialization.
Completion normally marks the final nonthrowing action, failure the
point before throwing, and destruction the start of the destructor body.
The fixtures have no later throwing work between a completion marker and
constructor return. For default member-array elements lacking a log
argument the [documented observations](fuzz/README.md#lifetime-observations)
are coarser. Slot and generation are test labels. Neither a physical
address nor the semantic object key is inferred from them.

These are exact checks of the **recorded** events. They rely on the
instrumentation, Rust emission, bounded arithmetic, translation and
execution. A shared omission from the instrumentation and the expected
word could escape them. They give no general theorem about when the
machine requests a destructor. That question needs a separate invariant
over reachable executions, including the code between cleanup requests.

## Which obligations survive the user code in a rollback?

The [adoption proof](Theseus/MemberRollback.lean) reaches a cleanup
queue. [Nested endpoints](Theseus/NestedLifetime.lean) characterize
individual transitions. A destructor can change shared data or throw
between those endpoints. We need the store reached by executing it to
identify the target of the next call.

[Ramananandro, Dos Reis and Leroy, POPL 2012, §§3.3 and 4.4–4.5](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf)
use continuations and induction on execution sequences to reason about
subobject lifetimes (Lemma 6, Corollary 7 and Theorem 13). We follow
that approach for the owner and active member. Their §8 leaves exceptions
and placement to extensions. Here the N4861 failure guard, suspended
exception and replacement generations are explicit.

[Rollback histories](docs/Rollback.md) project successful adoption and
named automatic destructor entry from real steps. The construction
invariant determines the unique queue issued at failure. An induction
through receiver binding, user instructions, retirement and barriers
proves reverse consumption and preserves the eligible suffix, even
at a cut inside a destructor. Disjoint edits justify individual frame
steps. In [the example](examples/nested_rollback.cpp) both destructors
write through a reference to the same scalar, and reversing them
would change the result. A second escaping throw instead terminates
in the throwing step.

There are two distinct identity arguments. A waiting member retains its
generation across protected edits. A lexical action on a transparently
replaced complete object follows the latest published lifetime, with a
diagnostic for an unrepaired gap. Neither permits use of an arbitrary
replacement at the same address.

These leaf results require classified construction and body segments.
[All-path certificates](Theseus/RollbackCheck.lean) separately quantify
over every unrestricted successor of four concrete core programs. This
gives exact observations without assuming that every path has a structural
derivation. Frontend checks and compiler comparisons have their own
[validation boundary](docs/Rollback.md#trust-and-reproduction).

## Can the program itself justify the cleanup history?

For [a checked single-root class table](docs/Lifetime.md), yes. We prove each
constructor against two continuations. Success exposes a registration
with a completed forest of members. Failure exposes the end of the
unpublished object after its internal rollback. The induction produces
both the initial storage facts and the frames needed to use those
continuations. It applies recursively to an unfinished child even when
that child already owns a completed subtree.

The [prefix invariant](Theseus/LifetimeResults.lean) joins prior events
and a derivation of the remaining steps at the same pending list. A
debt retains its entire live block. The proof permits writes to a
separate shared integer, calls and local exception handling. At each
supported instruction the unrestricted relation has the same successor
as the fixed one. The [checker](Theseus/LifetimeChecker.lean) uses static
layout, declarations and a conservative storage calculation. Its
soundness and the [execution proof](Theseus/LifetimeSafety.lean) are
independent of the example traces and exploration limits.

### What changes when evaluation orders compete?

For [ordinary core programs](docs/CoreLifetime.md), the validator checks
syntax and local obligations at each instruction, including every
permitted successor. The [prefix proof](Theseus/CoreSafety.lean) uses
the current store and [past observations](docs/Ledger.md). A separate
decreasing rank proves termination. At a placement fork the two arms
can publish different generations, so the proof allows different
continuations and outcomes.

In [the symbolic repair family](Theseus/RepairChoice.lean), after any
finite list of rethrows, one order of `X(i++, i++)` succeeds and the
other requires another reservation. The [translated retry case](docs/FixtureProofs.md)
also has a live sibling and nested members. The two trees occupy
disjoint storage but their destructors update one shared log. The
exact history proofs check entries independently of the log.
