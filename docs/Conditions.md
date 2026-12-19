# Verification conditions

Import `Theseus.Framework.VCMode` and the native translation. Conditions are
Lean goals. There is no success path for a theorem with an open condition.
This interface works with the existing scalar and buffer statements, scoped
calls and cleanup, and indexed state changes.

## Contracts and effects

`Framework.VC.Effects α` takes any Lean abstract state type. Define
`requires` on the initial state and memory and `own` as the indexed assertion
for a state at a memory. Supply `permits`, separate `normal` and
`exceptional` predicates, the physical `footprint` relation and `events`
on the added observation word. `budget` bounds the cumulative slots and
`charge` gives the exact increase in the block array. That increase includes
expired slots. A claim about storage still live or the absence of allocation
throughout a run needs its own footprint, event or stability proof.

`S.verifies` quantifies over initial abstract states, stores, continuations
and stacks. It uses `Indexed.Rule`, so each caller gets its independent frame
on resumption. `S.statement` checks a position in a definition and
`S.expression` takes the current expression, including calls. The postcondition
returns an existential witness owning the new resources. A raised exit must
satisfy the exceptional predicate.

[The assignment example](../tests/framework/ConditionsStore.lean) uses
`cpp_vc_store` at a selected integer assignment. `cpp_vc_effect y` verifies
the proposed successor's resources, transition, exit, footprint, word, budget
and exact cost. This last tactic also works on an effect postcondition after
`cpp_settle`. A user can supply ordinary proof terms at any of these goals.

Two additional [statement proofs](../tests/framework/ConditionsStore.lean)
test the framed store rule on these same native declarations. In
`clearReferent`, a caller supplies the address through an existential
and an equality. In `clearIndexed`, the write inside `clear_all` borrows
one element from an existentially packaged slice. The proof returns the
slice with just that element cleared. Both cases infer and preserve
an arbitrary caller frame, including when cells hold equal values.
The dependency audit checks that both use `Take.existsLeft`,
`Take.pureLeft` and the indexed write rule. The second must also use
the slice focus and restoration rules. These statement checks run on
each generated translation. They add two axiom reports per input and
no extra solver attempts to the 19-condition inventory.

## A loop proof and a repair

[The worked example](../tests/framework/ConditionsLoop.lean) clears an
arbitrary caller-provided slice from the end. Select a loop with
`cpp_select% (target.position 0)`. The position proof checks the containing
definition and top-level index. The rule also checks equality with the
**whole** current loop. Whitespace changes keep the selection valid. A
position pointing to a different command fails.

1. Start the buffer contract with `cpp_range_enter target` and introduce the
   inputs. `cpp_vc_step` takes one rule. `cpp_vc_run` repeats until it has
   no further step. Both accept an optional list of local contract instances.
2. At a pre-test loop without a separate increment, use
   `cpp_vc_loop sweep using (remaining xs) xs.length`. Its seven conditions
   are initiation, local bindings, cumulative slots, current slice, guard,
   body and exit. Use `cpp_vc_if condition` to split a buffer branch into a test
   and both continuations. Scoped bodies use `cpp_scope_enter` and
   `cpp_vc_run [contracts]` for calls, branches, returns, exceptions and
   the pending destructor queue.
3. Apply `cpp_vc_auto` for one attempt on each condition and work through the
   remaining goals. Signed representability of the index alone leaves
   `k < xs.length` after the length lemma. Strengthening the invariant to
   `k ≤ xs.length` before the decrement supplies exactly this fact for
   the next index. The failed proof and its reproduction are kept separately
   from the repaired proof in the opt-in campaign.
4. After stepping the body, `cpp_vc_next k` checks preservation, strict
   decrease, locals, slots and contents. The last condition needs the list
   lemma `oneMore`. The proposed alternative that the array never changes is
   false already for the single cell `[7]`. The kernel checks this refutation.

The rule elaborates through `Buffer.Runs.annotate`. A strict rank is required
for every continuing path. State may contain existential witnesses and the
current slice. Sequential loops can start on the exit path. For guards that
consume resources or stop with positive rank use `While.account`, as in the
[iterator proof](Search.md). Finite-prefix safety of an enclosing program
alone does not imply termination.

## Reporting and replay

`cpp_report` emits one JSON object with schema version 1, the number of
remaining goals in the current focus and their records. Each record has
`id`, `class`, `rule`, `required`, `span`, `resources`, `assumptions` and
`goal`. The rule identifies the generating premise and the required field
suggests an applicable next step. The span gives the first and last imported
source points available within the selected command. The embedding records
point locations only. The scan is bounded to 64 constructor levels. Missing
locations inherit the enclosing command when available. An abstract command
with no concrete site can have empty endpoints. Resource previews are
abbreviated. The full target and assumptions remain available in Lean.

```lean
cpp_report "index.pure.bound"
cpp_goal "index.pure.bound"
cpp_replay "index.pure.bound" => rw [lengthOf]; omega
```

Use the full reported ID, or a unique dotted suffix. Full IDs are paths
through the proof rather than source coordinates. An unknown or ambiguous
selector fails. The focused tactic can leave more obligations and all its
siblings are retained. `cpp_goal` prints a short version for the terminal.
The separate [branch test](../tests/framework/VCBranch.lean) checks that
solving one arm cannot finish a theorem with the other arm open.

If several residuals share one path, the first inspection assigns
distinct IDs such as `root.goal1` and `root.goal2` in proof order. IDs
already in use are skipped. Solving one sibling preserves the other
IDs, rules and source spans. These names are local to the Lean goals
and participate in tactic backtracking. In the
[method example](../tests/framework/ReplaySiblings.lean) two independent
preconditions come from separate calls. The test solves the observation
premise first and replays the mutation premise by its original ID.

For a direct premise of a registered `Table.Operation` lifted by
`cpp_client`, the report gives class `precondition` and names the
matched operation in `rule`. The `required` field gives the unsolved
proposition. The resource preview identifies the receiver by imported
declaration ID, its allocation root, the next slot and its current
binding. The report uses the call site when available, even under a
larger condition. These details come from the selected proof after
lexical lookup. If no method matches or a goal has no instrumented
parent, the report can have empty rule and resource fields. The
ordinary Lean goal remains available in every case.

With `set_option theseus.traceVC true`, rule applications and individual
`cpp_vc_auto` attempts emit separate records. Count rows with `attempt`
for solver measurements. The current example checks 12 loop and 7 assignment
conditions this way. The solver closes 12 of 19 on its first invocation.
The remaining conditions use domain facts and manual proof steps. The
example theorems have handwritten scripts. This is a condition metric only.

The [inventory check](../scripts/framework_vc_inventory.py) compares
each attempt with its module, goal ID, generating rule, class and initial
outcome. The clean controller independently reads these events from the
saved Lean transcripts. It rejects duplicate IDs and swapped classes even
when the total is unchanged. A branch-exit proof that emits only rule
events contributes no automatic solver attempts.

| Obligation class | Initially closed | Supplied later | Attempted |
| --- | ---: | ---: | ---: |
| Initiation | 1 | 0 | 1 |
| Guard | 0 | 1 | 1 |
| Body | 0 | 1 | 1 |
| Preservation | 1 | 0 | 1 |
| Progress | 1 | 0 | 1 |
| Exit | 0 | 1 | 1 |
| Footprint | 3 | 3 | 6 |
| Cost | 3 | 1 | 4 |
| Transition | 1 | 0 | 1 |
| Normal result | 1 | 0 | 1 |
| Events | 1 | 0 | 1 |
| Total | 12 | 7 | 19 |

These are the results for one generated case. The loop contributes
7 of 12 initial closures and the store contributes 5 of 7. The cases
differ in source position, initial values and the concrete execution.
They reuse the same symbolic proofs. Report the
[effectful cursor and drain loops](../fuzz/WhileVCs.md) separately.

## Reproduction

After building the importer, `Theseus.Framework.VCMode` and
`Theseus.Applications.RestoreContracts`, run

```sh
python3 -B tests/framework_conditions.py
lake env lean tests/framework/VCBranch.lean
```

The static test imports [erase.cpp](../tests/framework/erase.cpp), requires
stale rejection and checks both a full-ID replay of the failed bound and the
repair. It also checks a false content invariant, unchanged rank, wrong cost,
missing frame law, missing destructor and wrong exceptional result. The
[independent cleanup proof](../tests/framework/ConditionsCleanup.lean)
assumes public constructor, bump and destructor contracts. Its two exits
carry the actual event and restored ownership. Dependency and axiom checks
cover each proof including private helpers.

For an opt-in Ephyra run, set a durable `TMPDIR` to retain the printed run
directory across restarts.

```sh
export CXX=g++ CLANGXX=clang++-22
EPHYRA_TESTS=1 EPHYRA_SEED=470317 EPHYRA_REPLAY=470311:0 python3 -B -u fuzz/condition_proofs.py --boundaries
```

Each generated caller clears a subrange with independent sentinels. The model
checks the weighted result against complete exploration, fixed execution and
four native runs. The proof is open in the input length. The concrete result
comparison is separate. Cleanup controls use the same restoration function
and run once per campaign. Loop controls run on every case.

The unmerged comparison is limited to 10 million nodes. On the four-cell
edge this cut off with result 38. The same limit was reached after reducing
the typed input from `(3,170,4)` to `(3,0,4)`. The record preserves this
incomplete result. Only when the fixed, native and observed outputs already
agree and the diagnostic is exactly a node cutoff does the driver also run
the range campaign's coalesced comparison at 500,000 nodes. Both the original
and reduced source completed there with singleton 38. No proof uses either
explorer.

## Nested flow

Import `Theseus.Framework.BranchVC` to continue `cpp_vc_run` through nested singleton blocks that fall through in a scalar reference body. Each inner branch produces `nested.hit` and `nested.miss` paths with the source slot, its guard hypotheses and the enclosing statement span. A checked update also yields a signed range condition at its expression. Try `cpp_report "nested.step"` and `cpp_replay "nested.step" => cpp_vc_run` after peeling the block. The enclosing theorem still needs the suffix. The rule does not cover a declaration, an early return or pending destruction inside such a block. [Whole proof and selective replay](../tests/framework/BranchProof.lean) use the same header. `python3 -B tests/framework_branch_vcs.py` also drops the input range, changes the result and moves source locations.

The [nested campaign](../fuzz/branch_vcs.py) changes the outer threshold,
identifier, indentation and call input. It reuses the checked
`effect_clients` draws. All variants have the same branch structure.
The inner update runs only at zero for nonnegative inputs. Other selected
inputs either miss the inner test or skip both levels. The maximum input
is 22. No conversion or overflow is possible in the selected calls.
The same open signed theorem is checked on each fresh import. Its replay
variant checks that solving the range bound alone leaves the sibling
obligation. The client sees only the public contract. A separate link and
execution witness give an exact result. Four compiler runs and complete
bounded exploration compare the return value against the predicted
maximum of one and the input. Run this campaign explicitly.

```sh
EPHYRA_SEED=71024401 EPHYRA_TESTS=1 python3 -B fuzz/branch_vcs.py --boundaries
EPHYRA_REPLAY=71024401:0 EPHYRA_SEED=71024431 EPHYRA_TESTS=1 python3 -B fuzz/branch_vcs.py
```

## Loops with memory effects

Import `Theseus.Framework.WhileMode` for `Framework.VC.Traversal`. The caller
fixes the program, statement, initial memory, continuation, stack, result,
exact block charge, postcondition and cleanup property. The conclusion
exhibits the final memory and a terminating `To` segment into that continuation,
with both properties and the charge. The charge counts retired slots too.
The enclosing proof still has to reach the loop with its entry conditions.

Select an existing `Position` or use `cpp_select% (loopSite method index)`
for a method translated with one outer sequence. The tactic checks equality
with the actual pre-test loop, including the body and an empty increment.
Write a `Plan α β` for arbitrary abstract state and result types. Separate
`valid` and `footprint` describe facts and owned state. The `tested` relation
may change memory, and `move` describes a continuing transition. State
`rank`, `slots` and `value` separately. A successful guard may terminate
the loop with positive rank. A continuing iteration must strictly decrease
rank, preserve the result and balance exact remaining slots, including
the cost of the guard. The final test must account for its own changes.

```lean
  cpp_vc_step [site, plan, initial]
  cpp_report
  cpp_vc_auto
  cpp_goal "while.progress"
```

The equivalent explicit form is `cpp_vc_while site using plan initial`.
Both elaborate through `Plan.run` and `While.account`. The 16 goals cover
dispatch phase, initiation, initial footprint, value, cost and room, guard
evaluation, body execution, preservation of facts, footprint and result,
progress, cumulative cost, exit, cleanup and final guard cost. The guard
and body obligations use ordinary dispatch for arbitrary continuations.
The rule covers normal completion of each body and a false-test exit.
A throwing body, return or break needs a different control rule.

[Iterator search](../tests/framework/WhileSearch.lean) stops on an early
match or exhaustion and proves a scope-leave path for the selected result.
It assumes the iterator operation laws and reuses guard and stop lemmas.
The dependency check forbids the earlier continuation and traversal proofs.
[Node reclamation](../tests/framework/WhileDrain.lean) selects the loop
inside `IntList::clear`. Its postcondition identifies every released block
in the actual output memory. It uses the node delete rule and physical
layout laws. Each proof closes 3 of 16 obligations on the first automatic
pass. The other 13 use named replay.

The [replay test](../tests/framework_while.py) removes the node-count
invariant and obtains `r = xs.length` at `while.exit.nil`. Replaying the
printed ID reproduces the same open condition. Restoring
`paid + pending.length = cap` proves the exit fact. Insisting that the paid
count stays zero instead leaves `r + 1 = 0` at `while.preservation.first`.
A zero search rank leaves `0 < 0`, and omitting the guard-miss fact in the
accounting proof leaves a conditional charge. The test checks both native
imports, exact diagnostic spans, stale selection rejection, closure and
axioms. Run it from the repository root.

```sh
lake build theseus Theseus.Framework.WhileMode Theseus.Applications.Seek.Traversal \
  Theseus.Applications.Seek.Selected Theseus.Applications.ChainAccess Theseus.Library.IntList.Library
python3 -B tests/framework_while.py
```
