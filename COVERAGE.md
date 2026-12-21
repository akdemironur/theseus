# Feature and proof coverage

## Current measurements

The serial run at `352e371` on 2026-12-20 reproduced the fixed-policy
trace and differential counts measured at `34aaf1d` and `656ea04`.
Two new [scoped return rules](transfer/round2/Returns.md) raised the
audited declaration count by two from the 5,639 at `34aaf1d`.

The current [source inventory](tests/Audit.lean) sets a target of
5,665 audited results. It includes 24 declarations added since that run.

The run used C++20 on x86-64 Linux
with Lean 4.37.1, GCC 15.2.0, Clang 22.1.2 and Ephyra 0.0.1. Reproduce
the serial comparison and deterministic inventory together from the
repository root.

```sh
log=$(mktemp)
EPHYRA_REGRESSIONS_DIR=$(mktemp -d) EPHYRA_SEED=20261218 \
  scripts/check.sh --fuzz >"$log" 2>&1 && python3 fuzz/coverage.py --check "$log"
```

| Check | Result |
| --- | --- |
| Lean | 5,641 audited results and 149 proof scripts. The allowlist is unchanged. |
| Frontend | 587 checks passed, including 177 rejections. |
| Source inventory | 354 memory guards, 110 floating-point guards and 75 Lean guards in `Choices.lean`. |
| CLI | 67 single-file examples, one module example, 131 saved regressions, 18 fuel or trace checks and 207 additional probes. |
| Exploration | 222 CLI checks, 1,412 differential exact sets, 49 coalesced exact sets and 167 incomplete node searches. |
| Serial differential | 2,916 generated draws across 70 properties plus 177 fixed cases. The 3,093 defined cases yielded 12,372 native executions. |
| Model diagnostics | 204 UB and 13 termination checks. |
| Rust suite | 168 passing tests and 90 ignored in the final invocation. |
| [Step traces](#measured-step-rules) | 136 of 139 fixed-policy rules in 1,923,964 transitions. |

The full run at `2eba136` reproduced the differential rows and trace
table measured at `dbc911c` using a pinned CLI and a fresh regression
directory. All 55 sequential generator macro checks passed separately.
The unobserved fixed-policy rules were `arrayMissing`, `resumeScalar`
and `saveCall`. See the [clean reproduction](docs/LibraryReproduction.md)
for commands, fresh seeds and the separate generated proof measurements.

The [concurrent target](fuzz/Concurrent.md) passed its generator macro
check and all five ordinary tests. Eight generated and four fixed cases
gave 12 distinct sources, 11 distinct histories, 204 scheduled prefixes
and 48 native observations. For the one-command pairs, 48 cases covered
12,288 schedules. The Lean runner matched 396 complete histories.
The Rust scheduler and independent checker compared 1,092 visible prefixes.
These observations do not contribute to the sequential trace table.

The [tracked moves property](fuzz/tests/differential/tracked.rs)
added 16 generated and
four fixed cases, all with complete coalesced comparisons. The [reference-array
property](fuzz/tests/differential/ref_array.rs) accounts for 16 complete
coalesced comparisons. The [cursor traces](fuzz/tests/differential/search.rs)
added 29 complete DFS comparisons. The [MiniVector
property](fuzz/tests/differential/mini.rs) checked 24 generated and 23 fixed
cases with eight complete comparisons and 39 node cutoffs, including
the seven additional guard cases since `4816d02`. The list property added
34 histories, with four complete prefix comparisons and 30 node cutoffs.
The eight generated ring histories checked 37 prefixes against a deque.
One companion scheduling comparison completed and two reached the node
budget. The same seed completed all 13 ring comparisons
with coalescing enabled, including the five fixed cases. These count
separately from the DFS comparisons. The [two ring witnesses](Theseus/Library/Ring/Witness.lean)
independently establish reachability of 20 and 50.
The dynamic inventory and
ownership transfer properties added 55 histories with exactly checked
allocation and disposal events. Of the corresponding scheduling searches,
20 completed and 35 reached their node budgets. Each first-match
property produced 24 distinct clients and 19 specialization and range
shapes. Including boundary inputs, the two properties added 58 complete
comparisons against a list oracle, including
empty ranges, repeated values and absent keys. The proof and CLI counts
include subsequent checked changes. The [reverse generator](fuzz/tests/differential/reverse.rs)
produced 32 distinct draws across 23 storage, call and extent combinations.
Including ten fixed cases, 17 comparisons were complete and 25 reached the
node limit. The [queue generator](fuzz/tests/differential/queue.rs) produced
24 distinct operation shapes and checked 185 generated prefixes. With six
fixed cases it gave four complete comparisons and 26 node cutoffs.
The [local initialization follow-up](docs/LocalInit.md) covers the ten
remaining cutoffs with kernel-checked proofs. These totals retain the actual
bounded search results. The separate generated proof campaign contributes
no cases to these totals.
The [checker](fuzz/coverage.py) reads this section and the measured rule
table. It uses the last Rust run for both the draws and the traces. A
differential-only log checks the proof inventory against the source.
A full log also checks the reported declaration and proof script counts and
the CLI results. See
[the proof boundary](DESIGN.md) and [the disagreement log](DISAGREEMENTS.md).

## Supported slices

Every executable row below is covered by the generic step and run soundness
and fixed-policy completeness proofs. The last column identifies additional
checks or limits. Shared numeric, memory and control primitives are part of
the specification. The proofs do not verify an independent formalization
of the ISO text.

| Feature | Example or property | Additional evidence and boundaries |
| --- | --- | --- |
| Parameterless `int main()`, one translation unit | [return](examples/return.cpp), `fallthrough` | Kernel-checked 42, implicit zero and exact fuel boundary |
| Initialized locals, shadowing, assignment, references | [reference](examples/reference.cpp), [value](examples/value.cpp) | `reference_alias` and `load_write`. Kernel-checked ASTs and end-to-end CLI regressions produce 82 and 81. |
| Default-initialized locals and array initialization order | [First writes](examples/late_write.cpp), [earlier elements](examples/array_progress.cpp), `local_initialization` | `scalar_before_lifetime`, `load_initItem`, `localArray42` and `localArrayEarly`. Pointer and reference aliases, rank-one and rank-two arrays, recursion, inferred bounds and prefix cleanup. |
| Vacuous scalar and array completion | [LP64 cells and zeros](examples/default_cells.cpp), [unwritten neighbor](tests/default_neighbor.cpp), `first_writes` | `defaultDeclaration_iff`, `scalarTail_iff`, `DefaultDeclaration.completes`, `Memory.reserveLocalArray_default`, `Memory.vacuousLocal`, `Memory.fillScalarTail_auto`, `vacuousCells42`, `vacuousNeighbor`. Positive rank-one scalar arrays and scalar locals. |
| Ordered scalar array stores | [Reading an earlier element](examples/array_progress.cpp), [changing a completed prefix](tests/memory.lean) | `scalarStore_iff`, `storeItem_live_iff`, `storeItem_progress_iff`, `Memory.initItem_advance`. Assumes in-bounds storage with a tracked prefix at the point of the store. |
| Named scalar and class destinations | [Saving a local address](examples/local_identity.cpp), [self-reference](examples/self_reference.cpp), `inplace_initialization` | `declaration_iff`, `initialization_iff`, `reserveLocal_spec`, `initScalar_spec`, `shadowedInitializerUB` and `scalarCleanup42`. Includes cleanup before unwinding and aliases through reference parameters. |
| Class and member phases | [Nested destination](tests/inplace_aggregate.cpp), `member_initialization_phases` | `registration_spec`, `beginDestruction_spec`, `endRecord_ended`, `nestedDestination42`. Lifetime and stored contents are separate. Retirement and fresh reservation preserve tombstones. |
| `int`, `unsigned int`, `long`, `unsigned long`, `bool`, conversions | [integers](examples/integers.cpp), `assignments` | Conversions, wrap, signed division and remainder, bit operations, comparisons, shift errors and signed overflow |
| Short-circuiting, comma, conditional and assignment order | `scalars`, `scalar_sweep` | `plan_iff`, `select_iff` and `binary_iff`. Potentially conflicting unsequenced accesses may be conservatively rejected. |
| Blocks, if, while, do, for, break, continue | [loops](examples/loops.cpp), `exit_cleanup` | Loop iterations use a fresh scope. Early exits preserve pending cleanups. |
| Direct functions, overload selection, recursion and methods | `combinations`, [argument order](examples/argument_order.cpp) | Declaration identity, reference and value parameters, return values and references. Alternative rules have separate derivations. |
| Arrays, locations, one-past arithmetic, null, casts | [roundtrip](examples/roundtrip.cpp), `pointers` | `pointer_roundtrip`, `pointer_roundtrip_as`, `unspecifiedEq_symm`. Abstract pointer tokens are excluded from exact native comparisons. |
| Empty dynamic rows | [Throwing constructor sentinel](examples/empty_rows.cpp), `dynamic_arrays` | `compositeStart_iff`, `emptyRows42`, direct nonempty and missing-filler guards |
| Runtime array lengths and initialization | [Ordered prefix](examples/heap_prefix.cpp), [rethrow](tests/array_bound_rethrow.cpp), [throwing suffix](tests/heap_suffix_throw.cpp), `dynamic_arrays` | `arrayBound_iff`, `short_array_throws`, `beginAllocation_iff`, `publishArray_iff`, scalar prefix, rollback, exception identity and release lemmas, two kernel examples |
| Dynamic scalar and array allocation, single-record new/delete | [heap](examples/heap.cpp), [heap object](examples/heap_object.cpp) | Successful ordinary allocation, automatic and heap lifetimes, invalid and repeated delete diagnostics |
| Classes with scalar and reference members | [defaults](examples/defaults.cpp), [member addresses](examples/member_addresses.cpp) | Selected constructors, aggregate prefix initialization, default members, natural alignment, `relative_self` and separate bounds |
| Temporaries, copy and move construction, destruction and RAII | [temporary](examples/temporary.cpp), [RAII](examples/raii.cpp), `objects` | Implicit memberwise and explicit special constructors, direct lifetime extension and cleanup on normal and early exit |
| Parenthesized aggregates | [Reference element](examples/paren_aggregate.cpp), [inferred bound](examples/paren_array.cpp), `paren_lifetimes` | `elements_iff`, `Elements.count`, `aggregateInit_iff`, `aggregate_successors`, direct and nested binding proofs, kernel checks for completed and expired results. Array syntax applies CWG 2708. |
| Partial array rollback with extended temporaries | [Reading the reference](examples/rollback_reference.cpp), [independent counter](tests/rollback_order.cpp), `array_rollback_controls` | `guardOrder_iff`, `GuardOrder.perm`, `orderGuard_split`, `rollback_iff`, `Rollback.preserves`, `Rollback.aligned`, `elementAttachment_iff`, `ElementAttachment.cleanup`, `rollbackReference42` |
| Braced reference members | [Recursive binding](examples/recursive_lifetime.cpp), [arrays](tests/extended_array.cpp), `extended_lifetimes` | `promotion_iff`, `mark_preserves_cleanup`, `promote_spec`, occurrence and order proofs, kernel checks for direct and expired arguments |
| Same-type result paths | [Call control](examples/prvalue_argument.cpp), [explicit](tests/prvalue_result.cpp), [conditional](tests/prvalue_conditional.cpp), `prvalue_lifetimes` | `Binding.path_iff`, `Binding.barrier`, `Binding.extends_iff` and kernel results for both selected arms. Mapping Clang syntax to edges is trusted. |
| Glvalue binding paths | [Conditional](examples/selected_lifetime.cpp), [comma](tests/glvalue_comma.cpp), [base](tests/glvalue_base.cpp), `glvalue_lifetimes` | Independent reference plan and marked promotion, both correspondences, `unmarked_unchanged`, `marked_owners` and kernel results for a selected local, extended temporary and expired argument |
| Nested class members | [members](examples/members.cpp), `nested_members`, `default_member_initializers` | `fieldPlan_iff`, `fieldActions_append`, `fieldActions_reference` and kernel-checked nested access. Return, break and continue preserve teardown order. |
| Array-valued members | [Scalar array](examples/member_array.cpp), [failed construction](examples/member_array_cleanup.cpp), `member_array_lifetimes` | `memberArray_cleanup`, `finishMemberArray`, `memberPlan_iff`, two kernel-checked outcomes. In-order stores, reverse cleanup, element-wise copy and move, expired element diagnostics. |
| Whole-array address comparison | [Two arrays](examples/whole_array_equality.cpp), `whole_array_comparisons` | `completeExtent_iff`, `arrayAddress_extent`, `unspecifiedEq_iff`, `same_owner_fixed` and `wholeArrayComparison_iff`. Separate complete identity and arithmetic extent. |
| Local array declarations | [Completed prefix](examples/array_progress.cpp), `local_initialization`, [direct core guards](tests/memory.lean) | `arrayDeclaration_iff`, `ArrayDeclaration.bound`, `ScalarItems.ordered`, scalar and record reservation lookup, default and initialized row routes. |
| Multidimensional locals, temporaries and dynamic arrays | [Automatic](examples/local_matrix.cpp), [heap](examples/heap_matrix.cpp), `standalone_arrays` | `defaultRows_steps`, `heapMatrix42`, `arrayTemporary42`, dynamic and zero first extents, completed-prefix teardown, D21 and D22 |
| Multidimensional members | [Row addresses](examples/matrix.cpp), [cleanup](examples/matrix_cleanup.cpp), `multidimensional_members` | `buildRows_steps`, `Memory.row_cleanup`, `matrix42`, `failedMatrix42`, whole-array and row references, 250,000-row fuel test, scalar and class cubes. |
| Recursive zero-initialization | [Nested array](examples/zero_init.cpp), `recursive_zero_initialization` | `recursiveZero42`, destination forwarding and isolation, trivial constructor size bound, typed zero and explicit overrides. D18–D20 cover wrappers, list initialization and GCC. |
| Member-array copy loop | [40 elements](examples/large_array_copy.cpp), `large_array_copies` | `scalarCopy_steps`, `classCopy_pending`, `copiedArray42` and a fuel check on 250,000 elements. Throwing copy and move-to-copy fallback. |
| Record arrays and completed prefixes | [record array](examples/record_array.cpp), `record_arrays` | `memberActions_last`, `attachElement_commit`, `attachElement_cleanup`, kernel-checked array initialization, saved receiver identity, repeated fillers and reverse cleanup |
| Scalar union lifetimes | [Switch back](examples/union.cpp), [throw before](tests/union_throw.cpp) and [after](tests/union_cleanup.cpp) the store, `union_lifetimes`, `union_diagnostics` | `UnionData.exclusive`, `reactivate` and `commitUnion_spec` establish unique active membership, fresh generations and preservation of other storage. [Direct syntax only](docs/Frontend.md#how-are-union-members-selected). |
| Explicit scalar lifetime end and transparent replacement | [Repeated placement](examples/replacement.cpp), `scalar_replacement`, `placement_diagnostics` | `scalarTransition_iff`, `changeScalar_gap`, `transparent_replacement`, `generation_succ`, `no_revival`, `replacement42`, `endedAlias`. Complete mutable automatic `int` only. |
| Automatic class replacement | [Constructor retry](examples/class_replacement.cpp), [throwing destructor](tests/class_destructor_retry.cpp), `class_replacement`, `class_placement_diagnostics` | `class_unwind`, `class_publish` and `class_retirement_due` connect the checked destination, member generations and original exit. Mutable, same-type complete locals with ordinary scalar fields or scalar references. |
| Nested member replacement | [Three levels and retry](examples/class_member_replacement.cpp), [throwing member](tests/class_member_throw.cpp), `class_member_replacement`, `class_member_diagnostics` | `nestedFields_iff`, `treeTransition_iff`, `TreeTransition.shape`, `TreeTransition.retry`, `beginRecord_iff`, `memberCleanup_iff`, `nested_unwind`, `nested_finish_unwind`, `rebuildTree42`, `rebuildTreeGap`. Ordinary, non-overlapping fields in a complete local. |
| Deleted special members | [Usable overload](examples/deleted_default.cpp), `deletedSpecialPlans` | Clang resolves overloads and rejects deleted calls. Frontend tests check that deleted declarations receive no body. |
| Argument temporary throws | [Local](tests/local_temporary_throw.cpp), [member](tests/member_temporary_throw.cpp), [retry](tests/replacement_temporary_throw.cpp) | `adopted_before_leave`, `adopted_rollback`, `PendingMember.replacement_rollback`, `MemberRollback.member_result` and `local_result`. Model interpretation under review in D65. |
| Reachable rollback histories | [Shared referent](examples/nested_rollback.cpp), [escaping destructor](tests/nested_rollback_escape.cpp), `nested_rollback_orders` | [Structural derivations](docs/Rollback.md) give reverse eligible entry, execution through user bodies, normal consumption, live suffix at interruption and termination. `Bounded.exact` covers all modeled outcomes and projected words of four core programs. |
| Checked recursive rollback | [Class tables and effects](docs/Lifetime.md), [nested failure](Theseus/LifetimeExamples.lean) | `check_sound`, `lifetime_safety`, `Verified.rollback` and `Verified.terminates` cover every accepted table. `LifetimeInvariant.dispatch` and `registration` identify the actual instructions. Placement has separate conditional results. |
| Retained lexical cleanup | [Initial-state witnesses](Theseus/LexicalExample.lean) | `Owner.registration`, `History.current`, `History.implicit_target` and `History.gap` for a mutable complete automatic record under [controlled reuse](Theseus/LexicalCleanup.lean). |
| Second exception in cleanup | [Stop before sibling](tests/class_cleanup_sibling.cpp), [caught inside cleanup](tests/class_cleanup_caught.cpp), `termination` | `escapesCleanup_iff`, `exceptionEntry_iff`, `ExceptionEntry.handler`, `Step.throw_during_unwind`, `Step.rethrow_during_unwind`, `Step.bad_length_during_unwind`. Exact-type or catch-all handlers. |
| Lifetime changes and argument order | [Two initializers](examples/class_order.cpp), [peer copies](tests/class_copy_order.cpp), `class_argument_orders` | `runClassPath_commute` proves identical store or primitive fault for checked paths on distinct slots. `classCopyOrder_iff` proves the exact set {7, 42} when initializers read the other field. |
| Disjoint nested and mixed owners | [Deep aliases](examples/tree_order.cpp), [eight controls](fuzz/tests/differential/tree_order.rs), `class_argument_orders` | `NestedSlot.unique_root`, `LocalEdit.exchange_iff`, `TreePath.swap`, `runTreePath_commute_iff`, `runTreePath_flat_commute_iff`, `Step.placeClass_tree_iff` and `Step.commitClass_tree_iff`. Different initial faults need not commute. |
| Class replacement through references | [Selected destination](examples/class_reference.cpp), [nested replacement](tests/class_reference_nested.cpp), `class_reference_placement`, `class_reference_diagnostics` | Equal bindings give the same successors. Different complete slots have disjoint ordinary fields. A second reservation of the same pending slot is unsupported. |
| Selecting the replacement through a reference | [Conditional selection and retry](examples/placement_reference.cpp), [early read](tests/placement_reference_read.cpp), `reference_placement`, `reference_placement_diagnostics` | `scalarTarget_iff`, `selectedTransition_iff`, `selected_success_iff`, `Step.place_alias_iff`, `Step.endInt_alias_iff`, `cancelPlacement_selected`, `leave_reference_replacement` and `referencePlacement_result`. [Eligible bindings](docs/Frontend.md#what-reaches-lean-from-standard-headers) only. |
| Evaluating a placement initializer | [Retry](examples/placement_retry.cpp), [nested propagation](tests/placement_nested.cpp), [invalid read](tests/placement_read.cpp), [failed attempt](tests/placement_failed.cpp) | `placement_iff`, `placementAbort_iff`, `placement_gap`, `placement_publish`, `placement_unwind`, `cancelPlacement_reuse`, `PendingPlacements.unwind`. Distinct reserved slots up to the next intervening cleanup. |
| Default placement | [Old reference and new pointer](examples/placement_default.cpp), [early read](tests/placement_indeterminate.cpp) | `placement_default`, `Memory.initScalar_effect`, `Memory.default_replacement_alias`, `defaultPlacement42`, `defaultPlacementUB`. A first write preserves the new generation. |
| Retained subobject storage | [Sibling address](examples/retained_address.cpp), [array rollback](tests/retained_pending.cpp), `retained_subobject_storage` | `objectEnd_iff`, `finish_member_spec`, `ended_inaccessible`, `finish_owner_released` and `retainedAddress42`. Address identity survives until release. Access, repeated destruction and expired intermediate bases are checked separately. |
| Integer exceptions, rethrow and termination | [unwind](examples/unwind.cpp), `partial_construction` | `newException_fresh`, `rethrow_identity`, `failed_constructor_cleanup` and kernel-checked catch. Integer handlers by value or reference, plus catch-all. |
| Class exceptions | [Rethrow](examples/class_exception.cpp), [interrupting return](tests/exception_return.cpp), `class_exception_lifetimes` | `completed_iff`, `transfer_spec`, `throwValue_iff`, `handlerExit_iff`, `classRethrow42`, `exceptionReturn42`. Direct construction of flat base-free classes, exact reference catches and catch-all. |
| Base construction and destruction | [Pending base](tests/inplace_base_active.cpp), [completed branch](tests/inplace_base_branch.cpp), `base_initialization_phases` | `baseSelf42`, `baseRequirements_iff`, `baseConversion_iff` and a null conversion proof. Constructor arguments can designate the base. Conversions through inactive branches fail. |
| Direct, repeated and virtual bases | [inheritance](examples/inheritance.cpp), `base_conversions` | `baseCast_null` and `baseCast_shared`, ignored intermediate virtual initializers and failing base construction |
| Phase-dependent virtual dispatch | [dispatch](examples/dispatch.cpp) | Kernel-checked virtual receiver adjustment, inherited overrides, qualified calls, diamond paths and virtual deletion |
| Floating-point operations and representation | [floating](examples/floating.cpp), `floating_point` | [Integer-based rounding proofs](docs/Float.md), bit checks, subnormals, signed zero and NaN comparison. Finite arithmetic only. |
| Concrete free function template calls | [specialization](examples/specialization.cpp) | Selected mangled definitions preserve substituted reference binding. Lookup and instantiation are trusted to Clang. |
| Constant evaluation | [constant](examples/constant.cpp) | `constantContext_active` and kernel-checked calls in both modes. Private storage, lifetime restrictions and negative translation checks. |
| [Exact event validation](DESIGN.md#how-can-a-bounded-result-certify-a-lifetime-history) | [Instrumented rollback](examples/lifetime_trace.cpp), `exact_lifetime_histories`, `exact_local_rollback_model` | `columns_iff` proves equality of reported words, `clean_iff` characterizes prefixes. [Default member observations](fuzz/README.md#lifetime-observations) are limited. Instrumentation and expected words are trusted. |
| [Scalar evaluation order](docs/Evaluation.md) | [Delayed load](examples/order_load.cpp), [identity](examples/order_load_id.cpp), [division](examples/order_fault_left.cpp), [reversed](examples/order_fault_right.cpp) | `trace_choices_iff`, `Trace.nodup`, `Trace.left_before_right`, `Trace.short_circuit`, `Trace.abrupt_last`, `Trace.realize`, `Form.effects` and six kernel-checked exact sets. Integral expressions, nullary and unary direct calls. No general equivalence between legacy paths and context traces. |
| Interleaved calls in opposing operands | [interleaving](examples/interleaving.cpp), `call_schedules` | [Kernel examples](tests/Choices.lean) derive 1234 and 1324. The native oracle checks membership in 24 permutations. |
| Conversions between unary calls | [Pointer copy](examples/argument_conversion.cpp), [reference](tests/converted_reference.cpp), [throw](tests/converted_throw.cpp), `converted_call_orders` | `conversion_projection` and `capture_load` give the order and the value read. `capturedArgument_iff` proves the exact four results of a throwing call. |
| Unary calls across opposing operands | [Nested calls](examples/nested_calls.cpp), `nested_call_orders` | `chain_projection` proves child-before-parent order for every indexed leaf. `nestedCalls_iff` proves the exact three outcomes of a reference example. The Rust oracle checks chains with 3, 4, 6 or 12 allowed orders. |
| [Excluded behaviors](Theseus/Observation.lean) | `--query`, [comparison review](Theseus/Comparison.lean) | `evidence_iff`, `evidence_persists`, `assess_excluded_iff`, `potential_iff`. The review and native samples are external inputs. No automatic C++ verdict. |
| Bounded exploration | [Two argument orders](examples/argument_order.cpp), [24 call orders](fuzz/tests/differential/four_calls.cpp), [cutoffs](tests/explore.py) | `explore_sound` and `explore_iff` for the unrestricted relation. `argumentChoice_iff` proves the exact set for a concrete AST. Separate node, depth and arity limits. |
| Two-thread message passing | [publication](examples/publication.cpp) | [HB, visibility and result-set proofs](docs/Concurrency.md). The fixed run observes publication. A missed load is an alternative. |
| Primary module interface and importer | [counter](examples/modules), `module_imports`, `module_internal_linkage` | `module_init_order`, kernel-checked startup, shared field identity, internal linkage and visibility regressions. |
| Fixed-size library arrays | [standard array](examples/standard_array.cpp), `standard_arrays` | Kernel-checked reference iteration and subscript. Copy iteration, break, continue, bounds and escaped pointer diagnostics. |
| Fuel, fault reporting and outcomes | `tests/cli.py`, `tests/Audit.lean` | `exhausted` counts the exact live prefix. `initial_sound`, `run_complete`, `deterministic_complete` and `unique_complete` state the correspondence guarantees. |
| Clang translation and native execution | `tests/frontend.lean`, `tests/cli.py` | Tested outside the proof boundary |

## Exclusions

The implementation covers the [listed C++20 subsets](#supported-slices).
It excludes general multi-unit linking, external calls and I/O, arbitrary
headers and library implementations, and static storage outside the module
subset. Additional limits include volatile objects, general cv-qualified
storage, self-initializing references, deep pre-construction member designations, most
attributes, promoted compound assignments, indirect calls, switch and goto.
General by-value record parameters and returns,
overloaded user operators, copy and move assignment, general placement allocation,
general allocation failure, byte limits, typed standard allocation exceptions, temporary-binding
reference defaults, named class throws, by-value class handlers, downcasts, covariant returns, nontransparent
replacement, general union layout, variant aliases and general ABI layout are outside the model. See [frontend
limits](docs/Frontend.md) and [memory limits](docs/Memory.md).

No other C++ edition contributes to these totals. The alternative rules
represent selected legal orders. They do not enumerate every possible
interleaving. Passing these tests does not establish C++ conformance or
complete UB detection.

## Measured Step rules

The serial run completed on 2026-12-20 exercised **136 of 139 fixed-policy rules**
in **1,923,964 transitions**. The `finishClass` guard ran 77 times.
Escaping cleanup exceptions end in their originating rule, so counting
`terminate` steps alone would miss some termination outcomes. The `arrayMissing` guard covers a malformed
array AST that the frontend cannot produce. It has a direct Lean derivation
in [Choices.lean](tests/Choices.lean). The lifetime properties
now exercise the standalone `recordArray` expression through
temporary arrays. Local arrays enter through `arrayDecl` and initialize
their reserved destination directly. `saveCall` is a deterministic continuation
created only by the alternative `nestedOrder`. It has direct Lean tests.
Likewise, `resumeScalar` runs only after entry via `scalarOrder`.
The nine other zero-count rules are alternatives. These counts exclude
`--all` searches. The same file checks all nine, including the missed
atomic load and the nested call order. Counts from `python3 fuzz/coverage.py LOG`
measure rule labels in the serial Rust run, including diagnostics. They do
not measure every branch of a primitive or include hand-built AST proofs.

Rule | Hits
--- | ---:
abortPlacement | 38
again | 2618
aggregate | 1402
alloc | 82
allocateArray | 338
applyBinary | 81548
applyUnary | 95505
arrayAt | 46
arrayCopy | 125
arrayDecl | 615
arrayDone | 701
arrayFill | 2456
arrayFor | 11
arrayIndex | 46
arrayItem | 740
arrayMissing | 0
attachElement | 4801
attempt | 788
barrier | 16392
baseCast | 1062
baseInit | 624
beginCtor | 10064
binary | 90596
bind | 959
bindOuter | 879
block | 45889
branch | 32506
brk | 31
buildRow | 637
call | 16431
callOrder | 0
cast | 190318
catchException | 729
choose | 46033
cleanup | 1317
commitClass | 381
commitPlacement | 143
commitReference | 149
commitUnion | 158
cond | 702
constDecl | 80
construct | 8702
cont | 22
convert | 190412
convertBase | 1062
copyBegin | 125
copyClass | 1757
copyClassDone | 67
copyRow | 74
copyRowsDone | 28
copyScalar | 874
copyScalarDone | 57
ctorOrder | 0
decl | 10947
defaultArray | 112
defaultField | 369
defaultRows | 38
defaults | 190
deleteObj | 1242
destroy | 32548
destroyMembers | 33040
discard | 27168
drop | 41240
endCatch | 654
endClass | 110
endInt | 90
endObject | 33029
endReceiver | 190
evalField | 23368
expire | 83011
extended | 224
fall | 17843
field | 70225
fieldDefault | 168
fieldInit | 20176
fillTail | 1310
finish | 3093
finishClass | 77
fpLit | 149
free | 1242
handler | 39
heapObject | 556
initField | 22425
initList | 13
initLocal | 9814
initModule | 24
initRow | 400
initUnit | 48
interleave | 0
invoke | 16291
isConstant | 58
jump | 33221
leave | 83035
listRows | 87
lit | 79996
loop | 1225
markExtension | 224
member | 70234
missPublication | 0
nestedOrder | 0
newArray | 338
newObj | 673
onePastEq | 0
pack | 13
place | 186
placeClass | 476
placeDefault | 40
promote | 1345
publish | 11
publishArray | 173
push | 1837
raise | 689
rangeBegin | 11
rangeDone | 10
rangeItem | 30
recordArray | 27
recordMember | 323
register | 10919
replayCalls | 145
restoreConstant | 80
resumeScalar | 0
ret | 15639
retVoid | 110
rethrow | 69
retireClass | 195
rightFirst | 0
rowsDone | 160
rowsReady | 273
saveCall | 0
scalarMember | 525
scalarNext | 0
scalarOrder | 0
seq | 41353
skip | 27510
specialization | 250
startArray | 159
storeItem | 6985
terminate | 5
throwValue | 681
unary | 95519
uninit | 213
unionAssign | 82
unionDecl | 97
unionRead | 139
unwindCleanup | 3317
valueConstruct | 353
var | 142206
virtualCall | 135
