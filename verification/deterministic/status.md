# Deterministic verification development index

**[Soundness delivery](soundness.md).** The original experimental criteria
and [phase results](accounting.md) remain available for comparison. The [shared rule audit](core-audit.md#current-module-coverage) covered 289 framework modules, 279 application modules and the framework entry point.

Start with the [offline slice tutorial](tutorial/README.md) to verify a
caller, repair a loop invariant and change the implementation (`5440508`).
[Read-only array calls](../../tests/framework/scalar/README.md) have [inferred proofs](../../tests/framework/scalar-auto/README.md) and [source costs](scalar-cost/README.md). [Mutable arrays](../../tests/framework/mutable/README.md) accept invariants and measures. [Contract-only discovery](../../tests/framework/discovery/README.md) searches for both. [Scalar replay](../../tests/framework/discovery/strong/README.md) proves nine full caller-preservation contracts using that search. [Two additional signatures](../../tests/framework/discovery/strong/arguments/README.md) combine two or three extra scalar inputs with inferred initial bounds and slice observations. [Ordered observations](../../tests/framework/discovery/cuts/README.md) support a two-input threshold and distinguish strict and non-strict predicates. [Cell propagation](../../tests/framework/discovery/regions/README.md) proves seven mutable contracts with no supplied invariant or rank. The [decoder comparison](scalar-cost/total.md) checks all three interfaces. [Mixed postconditions](../../tests/framework/discovery/regions/README.md#mixed-postconditions) combine scalar equations with length and cell constraints. [Exact return witnesses](../../tests/framework/discovery/witness/README.md) bind a range and an input equation to the same natural number. [Null at zero](../../tests/framework/discovery/empty.md) extends all 34 public proofs.
The [eleven applications](applications/README.md) list statements, assumptions, controls and witnesses.
Inspect any of the 227 [public jobs](development/phases.md) from the project root.

```sh
python3 -IB verification/deterministic/development/phases.py details 3 agreement --fresh
```

The [matrix](matrix/README.md) reserves 75 rows and 890 arm slots. The [capability index](matrix/capabilities.md) links proofs and controls.
The [panel](panel/README.md) requires less mechanical work in at least two material body families
and two client families, lower mechanical and authored totals after deduplication and no lost successes.
Checkpoints after phases 2, 4, 7 and 11 require cumulative integration and measurement evidence.

## Phase guide

| Phase and change | Public development evidence | Main boundary |
|---|---|---|
| 0 · `22f84e3` | [Launch map](baseline-policy.json), [six preservation checks](b1_controls.md), [paired observations](b1_panel.md) and [replay pilot](pilot/README.md) | The [16-task source panel](panel/impact.md) saves 940 tokens by declaration and 983 by whole module. Paired execution remains open. |
| 1 · `f82f7fd`, `05d68c4` | [Four inspected proofs](b1_diagnose.md), [Moved Award](inspect-move.md), [Erase replay](inspect-erase.md), [spatial extraction](spatial.md), [eight write comparisons](b1_extract.md), [guarded replay](inspect-guard.md) and [shared reads](pair/shared.md) with [eight paired costs](pair/shared-cost/README.md) | [Separate copies](pair/identity.md) of the destructor fact fail the sharing check in either order. Loop effects need their own site proofs. |
| 2 · `0fce7d8`, `a11d6be` | [Six refinement and cost comparisons](b1_value_rows.md). [Views](views.md) for buffers, owners and chains, [nine installations and eight matcher comparisons](b1_views.md), [five pairs of clients](b1_adapter.md), [mixed cleanup](mixed.md), [twelve spatial proofs](b1_projection.md#spatial-matching) and four [matching and adapter combinations](matching/README.md) | [Two-client costs](view-cost/README.md) rise by 1,408 and 1,267 authored tokens for generated Queue and Unique views. [Individual methods](view-cost/direct.md) add 194 and 283 over the bundles. [One allocation](../../tests/framework/views/endpoint/README.md) holds the borrow, output and frame through cleanup. |
| 3 · `8f76a77`, `bc68e93` | [Six comparisons of loop facts](b1_projected_laws.md#loop-facts), [nine physical plans](b1_loopcuts.md#traversal), [loop comparisons](b1_traversal.md) and [physical effects](physical.md) on three traversals and [MiniVector potential](potential.md) across success and refusal | The potential bounds a sequence. Each operation still needs physical room. |
| 4 · `956015d`, `2e617b1` | [Active destruction and recurrence](b1_active.md). [Eight loop cleanup and eight recovery comparisons](b1_lifetime.md). [Twelve cleanup](b1_cleanup.md) and [twelve composition comparisons](b1_composition_law.md). [Child and parent failure](lifetime.md) return 42 and 24. The [active destructor](../../tests/framework/lifetime/ActiveCut.md) preserves a [caller frame](../../tests/framework/lifetime/ActiveFrame.md). [Growth](growth.md) and [UniqueInt](replacement.md) recover ownership. [Placement](renew.md) returns 48 through an alias, with a separate retry returning 42. | Each destructor needs a nonescaping body proof. [Eight loop and cleanup combinations](interaction.md) passed (`9a4bbfe`). Throwing growth uses a separate traversal with its own cleanup adapter. |
| 5 · `46a9640`, `5a54eac` | Five [propagation procedures](propagation.md), [checked discovery countermodels](../../tests/framework/discovery/inspect.md), [return and frame refutations](../../tests/framework/discovery/concrete.md), [30 instrumented applications](b1_infer.md), [linked proofs and returned memory](b1_links.md), [48 separate comparisons](b1_linked_infer.md), [templates](templates.md), [inference removal](inference-removal.md) and [source costs](synthesis-cost/README.md) at six sites, [recurrences](recurrence.md), [nine helper comparisons](b1_lemma.md), an [erase helper](erase-helper.md) and [two chain uses](chain-compare.md) plus [tree traversal and load coverage](auxiliary.md#a-binary-helper-with-two-uses) | Projections and local effects are supplied. Checksum requires length at most 65,535. Its [caller](b1_links.md#three-more-executable-callers) exposes the list head in a private header copy. |
| 6 · `99937a2`, `e15a6e5` | [Twelve normalization and join projections](b1_join.md), [exact frame certificates](separation.md), [reconstruction](reconstruction.md) on [seven judgments](b1_loopcuts.md#reconstruction), [guarded return planning](../../tests/framework/plan/returned/README.md) with [costs](guarded-price.md), [term sharing](normalize.md), [typed joins](join.md), [measured root and helper sizes](b1_traversal.md#size-of-the-root-and-its-supporting-proofs), [twelve selector comparisons](b1_specialize.md), [specialization](../../tests/framework/residual/README.md) for [both Queue clients](../../tests/framework/residual/queue-pair.md) and [shared imports](occurrences/README.md) | The join requires compatible control stacks. The import comparison covers one public pair. |
| 7 · `6b93e58`, `9112fea` | [Arithmetic certificates](b1_certificate.md). [Four equality projections](b1_traces.md#equality). [Fifteen comparisons](b1_projection.md#pure-reasoning) of [arithmetic and equality certificates](pure.md) and [typed dispatch](dispatch.md) on 31 pure leaves plus [capacity in list reversal](../../tests/framework/pure/linked-room.md) and [six generated updates](../../tests/framework/pure/linear-reference.md) and [six checksum invocations](../../tests/framework/synthesis/edges/README.md) | Internal rules cover a bounded vocabulary. Failure returns the obligation. No external solver is required. |
| 8 · `b06a55a`, `bee3086` | [Declaration maps and counters](b1_countmap.md). [Operator selection and combined clients](b1_mixed.md). [Six algorithm comparisons](b1_projected_laws.md#algorithm-instances). [First match](algorithm.md) reaches [three callers](seek-client.md). [Hit count](count.md) covers four iterator and element combinations. | [One invocation](count.md#one-invocation-through-all-four-calls) reaches replies 3, 2, 3, 2 and retires all 48 slots. New operators require checked bindings and laws. |
| 9 · `ef819d1` | [Eight reader and proof comparisons](b1_for.md). [Two scalar for loops](../../tests/framework/lowering/README.md) exercise continue and early return under [C++20 rules](lowering-clauses.md). | [Reached exit stores](../../tests/framework/lowering/exits.md) give 2 in 159 and 143 steps. [Increment owners](../../tests/framework/lowering/tick-binding.md) agree. The Clang JSON projection is trusted. [Invocation](../../tests/framework/lowering/entry.md) includes binding for an evaluated argument, giving 160 and 144 steps. [All initialized arguments](../../tests/framework/lowering/symbolic.md) have exact outcomes and lengths. Two returns of 14 take 310 and 318 steps. The [same field fault](../../tests/framework/lowering/orders.md) takes 38 or 41. Pending class destructors are excluded. |
| 10 · `9f9f4d5`, `3505819` | [Eight protocol comparisons](b1_traces.md#pending-operations). [Trace balances](protocol.md) and [equal FIFO replies](equal-returns.md) retain worker identity and sequence number. | [Event reconstruction](protocol-comparison.md) derives 60 of 78 items (`f1cbfff`). [At join](protocol-commits.md) six worker identities recover 36 of 42 record fields. Live FIFO cuts need a choice among nine codes in the worst case. [Reached releases](protocol-frame.md) require an intact caller frame. [All 20 and 924 complete histories](protocol-realize.md) have normal paths under one mutex. No fairness guarantee. |
| 11 · `39f2766`, `02a9fc5` | [Ten dependency comparisons](b1_records.md), [two live sessions](b1_editor.md), [four tutorial preparations](b1_prep.md), [versioned editor changes](editor/README.md), [five signed count versions](b1_count.md), [five owner resets](b1_reset.md), [two changed layouts](b1_wide.md), [five changed destructor bindings](b1_idle.md), [getter replacements](b1_changes.md), [live counterexamples](b1_changes.md#live-counterexamples), [getter revalidation](b1_changes.md#checking-a-stored-implementation-against-a-new-program), [hint removal](../../tests/framework/pruning/README.md), [recovery and pruning comparisons](b1_separation.md) and [whole-file costs](applications/costs/README.md) | [Application plans](b1_apps.md) cover 44 arms. [Scripted diagnoses](applications/paired.md) distinguish both omissions on all eleven (`4b8f9f7`). [Source spans](applications/costs/spans.md) cover 182 anchors (`3164941`). [Resolved imports](applications/costs/closure.md) include 21 more generated modules. [Checked receipts](invoke-audit/launcher.md) bind five jobs to their exports. [Source masks](applications/costs/categories.md) separate 5,831 tokens outside the earlier comparison arms. [87 support files](applications/costs/support.md) add 183,885 classified tokens. [Prior shared code](applications/costs/historic.md) adds 127,795 tokens without a discount. The [complete source union](applications/costs/retained.md) assigns each of 159,843 Lean lines one category. Matched effort remains open. |
| 12 · `97bb8fc` | A public [finite stack](../../tests/framework/finite/README.md) and Award use [one entry rule](../../tests/framework/public-entry/README.md). The [public stack audit](../../tests/framework/stack-entry/README.md) traces all nine calls through installation and the independent witness. | The [public client](transfer/client.md), [arithmetic laws](transfer/laws.md) and [selection procedure](transfer/selection.md) with [ordered decisions](b1_draw.md) precede independent trials. [Eight first attempts](b1_first.md), [assistance](b1_assist.md) and [seven paired changes](b1_maint.md) have synthetic checks. A [decision reader](b1_decision.md) checks paired observations. Transfer trials remain open. |
| 13 · `a0a0415`, `9cc52f5` | [Source installation](packages/README.md), [independent reader](package-audit/README.md) and [edited relink](edit-package/workflow.md) | The [B1 inventory](b1_snapshot.md) binds the revision. The [registry gate](b1_registry.md) has source and synthetic checks. [Reservation checks](b1_coverage.md) enforce grouped commands and campaign order on synthetic schedules. The [resolver](b1_resolver.md) tests 87 controller types together, including [34 serial stages](b1_reviewed.md) and [31 build, history, extension and table jobs](b1_release.md). [Generator controls](b1_modegate.md) require all sixteen registrations. [Generated proofs](b1_modes.md) cover all 16 groups across 43 development inputs and 246 modules. [Public proof receipts](b1_public.md) cover 61 source jobs in the catalog. The [direct monitor](b1_direct.md) distinguishes exit, failure and timeout. [Driver tests](b1_driver_tests.md) use a source inventory. [Two closure inventories](b1_modeclose.md) resolve 44 required names. [Ordered accounting](b1_complete.md) reads both delivery receipts. Integrated execution remains open. |

The [scaling controller](b1_stress.md) binds 80 separate measurements.
The phase 6 scaling inputs vary [calls and live objects](stress/queue/README.md),
[guard depth](stress/branches/README.md) and [completed members](stress/prefix/README.md)
at sizes 1, 2, 4, 8 and 16 (`7fc7a91`, `78899b4`). For example, the
two-member plan proves adoption of blocks 3 then 4 and retirement of
4 then 3. The [receipt reader](stress/receipts.md) checked six samples
and 16 negative controls per sample (`eafc3f9`). The [profile checks](stress/profiles.md)
extended coverage to 21 tests per sample and recovered 14 heartbeat
estimates from the stored traces (`acc077e`). The
[term measurements](stress/README.md) cover 52 theorem occurrences
and 43 local module acknowledgements (`fce0a51`). [Six matched pairs](stress/paired.md)
compare 44 statements and two local definitions (`8550db1`). The [additional stress pairs](stress/scaling.md) cover all Queue and guard sizes and rollback through eight. The original methods hit their time limit at 16. [Grouping and cuts](stress/prefix/grouped.md) certify all 32 events on that input. Nine proof routes on the [guarded owner](mix-owner.md)
and [iterator](mix-iterator.md) preserve the same respective statements.

## Three kernel theorems and their applications

**Joint inference, phase 3** (`36dea84`, `b240af3`, `a658c0d`).
[Model.Laws.rule](../../Theseus/Framework/JointLoop.lean) derives the final
test payment and indexed ownership update from the same guard and body
effects. [Object search, list clear and partial drain](joint.md) use
the rule. [Numeric and physical search](physical-synthesis.md) shares one induction (`5ae042c`). After two deletions from three nodes, the false guard costs
one slot and the suffix survives. [Numeric synthesis](owned-progress.md)
uses local room bounds for both machine paths and projects releases without a suffix cost theorem. [Both clear sites](../../tests/framework/joint/README.md)
use the same loop in the interleaved caller and preserve exact result 17.
[Agreement](agreement.md) excludes combining equally priced deletions
at incompatible cursors. The [matched routes](traversals/routes.md)
include handwritten plans, explicit construction and separate passes.
The selected mechanical union costs 11,703 tokens jointly and 11,647
separately. These spans exclude engine costs and cannot justify promotion.

**Proof transport, phase 8** (`39f12fc`, `c3e0c8a`).
[Transport.method](../../Theseus/Framework/Transport.lean) lifts a local indexed
proof under checked dispatch, closure and correspondence of all successors.
In the [two shifts](pair/transport.md), A's advance moves from function
1 to 6 in BA. The [transported getter](pair/assembly.md#reading-the-shifted-field) moves from 2 to 7 in that same caller. B's destructor moves from 1 to 15 in AB.
[Both header maps](pair/assembly.md) cover all 37 local IDs and 19 functions (`a3d4085`).
Competing lookups, dropped deletion and omitted choices
break the checks. The rule covers direct nullary methods on one field.
The [combined links and witnesses](pair/combined.md) separately establish
the exact terminating observations for both include orders.
[Four link routes](pair/routes.md) establish the same eight outcomes
with prefix, generalized, stable-name and transported proofs (`9a28d88`).
[Eight separate projections](b1_transport.md) check the operation,
result and controls and count the imported source of each method.

**Semantic invalidation, phase 11** (`e033c70`, `ff8740d`, `a3158fb`).
[Plan.coverage and Plan.Checked.revalidate](../../Theseus/Framework/Revalidate.lean) relate the
complete typed trace to fresh resolution under the current arguments.
[Receipt exchange](pair/receipts.md) checks the current premises.
The [retained proof experiment](choice/retained.md) consumes Count's
original miss proof and Reset's original null branch inside their
[edited parents](pair/reuse.md). Both rebuild the changed sibling.
[Shared variables](pair/sibling.md) force revalidation after the final assignment (`87fd10c`). [Current declarations](pair/current.md) bind both retained proofs to their actual local variables and enclosing scopes.
Priority, lifetime and stale binding controls guard a bounded resolver.
Arbitrary tactic reads fall outside that model.
The [152 edit projections](b1_icontrol.md) bind the preceding proof in each arm. Development checks exercised 21 getter comparisons, seven enclosing proofs and eight dependency traces.

## Seven required outcomes

Each outcome requires its own final driver verdict.

1. **Parallel execution** (`f671218`). The [pilot](pilot/README.md)
   independently confirmed at least 7.103 seconds of overlap between
   two kernel processes. Memory pressure limited the full 23-job mix
   to one worker. The [B1 reader](b1_overlap.md) checks both child lifetimes and limits later waves to the full group’s ceiling. The [occurrence comparison](b1_shadow.md) binds the role pair to this verdict. The [outer ledger](b1_barrier.md) prices interrupted attempts and shared commands. [Cumulative checkpoints](b1_checkpoint.md) check four schedules and 36 companion roots. [Role checks](b1_checkpoint.md#projection-controls) bind 244 public slots in synthetic readings and carry the outstanding obligations of four timeouts.
2. **Independent composition** (`f8d2820`, `000de1b`, `1d95ed0`).
   [Accumulator](pair/accumulator.md) has a [countdown substitute](pair/equal.md)
   with the original four-slot construction charge. Its [source cost](pair/substitution-cost/README.md)
   increases by 814 mechanical tokens. [Three derivations](pair/countdown-comparison.md)
   retain both clients at 4 and 10. [Standalone comparisons](pair/baseline-comparison.md) check three routes on A and two on B. The [comparison reader](b1_substitution.md) binds twelve slots. [OwnerCell](pair/owner.md)
   covers transfer and recovery. A [one-line change](pair/bad-owner.md) refutes both public specifications. [Standalone scopes](pair/isolation.md)
   check visibility. Both combined links return 7 with 19 slots and
   destroy receiver 11 before source 6. The allocation witness is existential.
3. **Incremental savings** (`a0ac2c3`, `a3158fb`). [Ordinal replay](choice/probes.md)
   removed six and two candidate visits but increased elaboration.
   Reopening the actual terms reduced elaboration in single observations.
   A [declaration reuse control](choice/observer.md) now holds getter
   reuse fixed (`e199412`). In the [Lake comparison](warm/README.md)
   two commands saved 697,830 and 2,057,845 elaboration heartbeats.
   With [explicit ranking evidence](warm/ranked.md) the parents alone
   saved 362,705 and 1,965,051 including validation. [All commands after imports](warm/whole.md)
   saved 362,704 and 1,970,774 once. The [meter audit](warm/whole.md#does-the-counter-change-the-proof)
   matched 41 local declarations across six pairs. [Including scope checks](warm/bound.md) saved 324,426 and 689,454 against declaration reuse. The [edit reader](b1_edit.md) binds 100 measurements and 20 comparisons. The [origin checks](b1_edit.md#verifying-the-installed-dependencies) cover 60 preparations. [Paired measurements](maintenance/README.md) remain open.
4. **One invocation** (`49642d3`, `0fe73f3`). [Five jobs](../../tests/framework/invoke/README.md)
   cover Award, Erase, Queue, Unique and Combined, with explicit exports. [Isolated installations](../../tests/framework/invoke/isolated/README.md) check Queue, Unique and Combined before the providers become visible. [Restricted providers](../../tests/framework/invoke/isolated/narrow.md) preserve both Queue and Unique links with the watched prior solutions absent.
   The [input audit](invoke-audit/README.md) follows 47 roles per arm. The [B1 reader](b1_invoke.md) keeps ten ordered results. The [active combined client](applications/costs/scope.md) uses the decoded entry. Both forms passed, with 3,663 extra Lean tokens including dependencies.
   Award uses specifications, the middle three use domain laws and
   Combined uses public contracts. [Public law search](../../tests/framework/invoke/search/README.md) preserves the AB installation and proves two standalone B clients. The original history names blocks
   11 and 6. [Derivation from the entry](../../tests/framework/derived/README.md)
   recovers both in AB (`bb52f45`) and [BA](../../tests/framework/derived/reverse/README.md). [Checked conversion](pair/bridge.md)
   selects all nine provider arguments without a constructor alias.
   [Paired construction](../../tests/framework/derived/owners/README.md) derives both owner sites, the payload and the counter plan. One lifetime theorem covers both layouts and both original open contracts hold.
5. **Specification checks** (`2f225da`). [Offline queries](../../tests/framework/specification/README.md)
   distinguish contradictions, excluded inputs, [unreachable branches](../../tests/framework/specification/README.md#guard-evidence) and
   weak posts. Debit at five returns one. A weak post permits two.
   [UniqueInt ownership](spec-audit/ownership.md) holds through transfer
   and disposal on every covered history of program A. The
   [independent reader](spec-audit/README.md) separates 12 checked
   claims from five synthetic notices. [Constructor checks](spec-audit/README.md#status-constructors) reject mislabeled diagnostics. [Two ownership edits](spec-audit/changes.md) preserve 42. Only readoption preserves disposal.
6. **Automatic public library** (`97bb8fc`). The stack checks 36 rows,
   arbitrary legal finite operation words and a caller returning 20,120,111.
   The first caller exhausted resources. A generic scope proof enabled
   development closure. [Static prices](finite-cost/README.md) rise from 394 to
   5,795 with the engine and to 5,933 with the [outcome rule](../../tests/framework/finite-automatic/README.md).
   [Isolating the caller](../../tests/framework/finite-open/README.md) from all six bodies brings the [total to 6,466](finite-cost/open.md). The [installed table audit](finite-cost/rows.md)
   follows nine calls through the actual provider and checks both
   the sequence proof and the normal outcome. [Hiding the inventory and encoding](../../tests/framework/finite-hidden/README.md) raises the [positive cost](finite-cost/hidden.md) to 8,310. Both clients give the same result. The [first attempt reader](transfer/public_score.md) rejects promotion of a retry in synthetic journals. [Four public records](b1_seals.md) precede scoring. [Score binding](b1_score.md) checks the handoff to selection. The stack remains a development example. The [two nested callers](../../tests/framework/transfer/composed/README.md) use the unchanged public script with distinct operation keys and reject swapped calls.
7. **Source packages** (`a0a0415`). The offline commands cover A, B
   and Both. Installation controls include missing inputs, version
   conflicts and registration leakage. A [separate observer](package-audit/occurrences.md)
   checked 35 repeated theorem payloads (`630dc17`). Partial helper
   skips earn no body credit.

## Integrated edit

The [portable change](edit-package/README.md) commutes the operands of
the accumulator increment. The [workflow](edit-package/workflow.md)
reselects A, rechecks five unchanged B modules from the local build,
transports B's destructor and relinks the unchanged public caller.
The development sequence checked 24 claims and acknowledged 84 modules.
The [projected caller](edit-package/projection.md) checks the open contract
before loading providers and derives 7, 19 slots and both destructor
entries from the edited AB entry (`50bfe24`). Both [dependency graphs](edit-package/dependencies.md)
have 39 nodes and 40 edges. [Adding two](edit-package/reject.md) gives 8 in both orders. The [independent reader](package-audit/projected.md) checks
the three stages and rejects 38 mutations (`789fdeb`). Comparing
[both projections](edit-package/comparison.md) extends that to 53.
The original projection was checked retrospectively. The ordered test
rejects that sequence. The [ordered package driver](development/workflow.md)
has synthetic protocol tests. The [B1 adapter](b1_workflow.md) binds both arms to one reviewed job and compares [both installation paths](b1_installations.md) on synthetic receipts. The [consumer controller](b1_consumers.py) checks input bytes before use and separates both SDKs. The live comparison and final verdict remain open.
