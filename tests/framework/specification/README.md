# Checking an explicit specification

Use the pinned local Lean toolchain, the native importer and the project's
previously fetched dependencies. From the project root, build the listed
targets if absent. Then replay without fetching packages or running C++.

```sh
lake build theseus Theseus.Framework.Client Theseus.Framework.SpecCheckMode \
  Theseus.Framework.SpecCheckBranch Theseus.Library.Unique.Witness \
  Theseus.Applications.OwnerLaunch
lake env bash tests/framework/specification/replay.sh
# Use the absolute path printed on the first line of the preceding command.
lake env bash tests/framework/specification/check.sh "$root"
```

The script prints its new temporary directory. Each arm contains the native
import, Lean objects and logs. The original and contract edit must have
byte-identical imported modules. Every debit program uses the same module
name, isolated in a separate Lean process and search path. The only shared
test modules are the contract and the dependency auditor. The ownership
example rechecks the tracked UniqueInt import without changing it. The run
compares all 17 report records to `status.expected` and exits nonzero on any
failed proof, audit, import or report mismatch.

The second command checks the saved modules in five independent search
paths. It inspects the raw declaration bodies, including repeated equation
theorems with equal types, and checks that named claims are present. It
uses the project's three-axiom allowlist and compares the entire kernel
replay log per group, with 13, 6, 5, 8 and 4 acknowledgements respectively.
Repeated module names in different groups count once per group.

## A new question

Import `Theseus.Framework.SpecCheckMode` in a normal Lean proof and open
`Theseus.Framework.SpecCheck`. Declare the independent contract first.
`Contract I O` takes intended inputs, resource requirements, a precondition,
feasibility, a postcondition and an intended observation. Define a
`Source I O` with the imported program, a selected definition, zero-based
statement index in its outer block, binding to the actual entry input,
result code and predicate on allocation histories. The command requires a
nonempty source position from the selected statement. See
`DebitContract.lean` and `DebitSource.lean`.

```lean
cpp_check_spec tooWeak on source against weak checks (.permission 5 2) :=
  by cpp_spec [weak, exactly, Fits]
```

The command checks an ordinary closed Lean theorem, rejects unapproved
axioms, then reports its name, source site, ABI key, query, contract and
typed status as JSON. Inspect the result with `#print tooWeak`. The optional
`cpp_spec` tactic reduces the supplied definitions and evidence, then tries
kernel decision and integer arithmetic. Supply ordinary Lean proof terms for
the remaining obligations. No application recognition or inferred intent
is involved.

- `.inconsistent` rules out every input satisfying the precondition.
  `.excluded i j` requires an intended, resourced input excluded by the
  precondition and a separate admitted input.
- `.unreachable dead branch i y` proves both exclusion of the branch
  predicate under the precondition and absence of that edge from every
  execution of this program entry. The [guard rule](#guard-evidence)
  requires a concrete sibling and a checked input interpretation.
  The final outcome may have a separate execution witness.
- `.permission i y` demonstrates a feasible, allowed outcome violating the
  observation. Feasibility is an explicit domain predicate. Only execution
  evidence includes the initial-to-final machine projection.
- `.witness i y` requires permission, observation and execution.
  `.counterexample i y` requires a legal input, feasible actual execution
  and violation of the named contract. `refuted` converts it to a negation
  of `Correct`.
- `.survival i y` records that one execution satisfies the contract.
  `.equivalent alternative` proves equality of the named observation
  relations on all legal inputs. The body proofs separately connect the
  selected implementations to those observations.
- `cpp_check_spec on source against weak reports .unknownEquivalence`
  records an unchecked diagnostic with a null theorem. The five diagnostic
  fixtures exercise the notice channel, including timeout and incomplete
  search. These are synthetic notices and make no claim about elapsed
  searches. A failed proof stops elaboration.

## Distinguishing reports from proofs

The command reduces a diagnostic to a constructor of `Notice`. For
checked evidence it reduces the status of the proved test to a
constructor of `Status`. A transparent abbreviation for `.timeout`
therefore reports a timeout. An opaque definition named
`Notice.contractCounterexample` is rejected before any JSON is emitted.
Use both `checked` and `theorem` when reading the record.

Check [the report controls](DebitTags.lean) against the saved original
translation with the command below. It checks the complete records for
five notices and a checked contradiction. It also checks two errors.
These controls leave the 17 panel records unchanged.

```sh
lake env bash -c 'LEAN_PATH="$1/original:$1/common:$LEAN_PATH" lean -j1 tests/framework/specification/DebitTags.lean' _ "$root"
```

## Scope of the examples

At five the original debit stores and returns one. A contract requiring two
fails on that execution. A changed body subtracting three returns two,
violating the original postcondition. Changing the cutoff from four to five
preserves both stored and returned values for all legal credits. The proofs
make no assertion of equality of branch traces. A separate check shows the
weak interval postcondition permits two even though the linked original
cannot return it. Universal proofs and concrete witnesses use separate
modules. The audit follows their transitive dependencies.

UniqueInt transfers a single dynamically allocated int. The output
projection checks a release matching that allocation and an empty final
inventory. The witness refutes a claim of retention. An intentionally weak
contract also permits a modeled leak. This last permission supplies no
execution. The checked history covers one execution only. The existing
all-choices caller proof is audited
separately. The command handles normal integer results with explicit
history predicates. It does not establish completeness of input search.

[Two replacement bodies](../../../verification/deterministic/spec-audit/changes.md)
keep the same contract and return 42. One leaks the allocation. The other
transfers it again and preserves the observed disposal. The extension
has its own [two expected status records](changes.expected).

## Guard evidence

The [Debit proof](DebitGood.lean) selects the first statement of
`debit(int&)`. Its guard reads the reference and compares it with the
integer literal 4. Under `funded.pre` no admitted input satisfies
`credit < 4`. At the concrete entry the reference holds 5, the else arm
executes, and the outcome is 1.

The check has three independent requirements.

* [`Guard.lt`](../../../Theseus/Framework/SpecCheck.lean) reads the
  actual formal and leading comparison. It requires equivalence to
  the supplied predicate on **every** integer, in the requested
  polarity. `Guard.operation` derives agreement with the machine
  operation. Guards outside this fragment need a checked interpretation.
* `reachedSibling` checks the bound input, selected body, value,
  continuations, memory and both arms at a reachable sibling choice.
  The ordinary edge witness checks that the machine can take this step.
* [`noEdge`](../../../Theseus/Framework/SpecCheckBranch.lean) uses
  `successors_complete` at every expansion. Induction on the search
  budget proves that every reachable state misses the forbidden edge.
  A truncated expansion or exhausted budget fails the check. This
  conclusion concerns the program entry, including every allowed
  evaluation order. An unrelated choice at the same source location
  can cause conservative failure.

The [controls](DebitControls.lean) exhibit an always-false predicate
satisfying the former abstract and witness premises. The guard rule
rejects it. They also cover reversed polarity, another statement, a
different threshold, insufficient fuel, incomplete choice enumeration
and attempted exclusion of the witnessed arm.
