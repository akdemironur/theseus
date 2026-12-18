# Feature and proof coverage

Recorded on 2026-12-18 for C++20 on x86-64 Linux, with Lean 4.37.1, GCC 15.2.0,
Clang 22.1.2 and Ephyra 0.0.1. Reproduce from a fresh checkout with
`EPHYRA_SEED=20261218 scripts/check.sh --fuzz`. See
[the proof boundary](DESIGN.md) and [the disagreement log](DISAGREEMENTS.md).

## What ran

| Check | Result |
| --- | --- |
| Native build and Lean kernel checks | Clean build passed. All 74 audited results use only standard Lean axioms or none. |
| Frontend | 98 checks passed, including 40 located rejections. |
| Storage and numeric properties | 107 memory guards and 110 floating-point guards passed. |
| Message passing | 15 guards, 14 proof examples and 18 audited theorems passed. The theorems are included in the audit total. |
| CLI | 24 single-file examples, a two-unit module example, 10 saved regressions, 4 fuel or trace checks and 38 additional probes passed. The last probe covers an escaped standard array element and was added after the clean run. The complete local check passed again. |
| Differential suite | 808 generated draws across 28 properties plus 19 fixed scalar cases. Each of 827 defined cases ran on GCC and Clang at both `-O0` and `-O2`, for 3,308 native executions. |
| Diagnostics | 41 UB and 5 termination checks ran only in Lean. Six ill-formed programs were checked by the frontend and both native compilers without executing them. |
| Generator validation | 16 macro checks at 10,000 draws each. 14 regular tests cover all 16 generators at 4,096 generation and 4,096 shrink checks each. Some finite domains have repeated draws. |
| Replays | Saved examples and seeded cases for D7, D10, D11, D13 and D14 pass. [Commands](fuzz/README.md#seeding-and-replay) use seed 20261218 and zero-based indices. |
| Strict compiler reproducers | Two GCC prefix-increment checks reproduced D1. One Clang module check reproduced D15. These three expected failures are excluded from the passing comparisons. |

The default Rust run reports 57 passing tests and 19 ignored. The script
runs 16 ignored generator checks separately. The [strict checks](README.md)
retain the language-required answers. The float comparisons add
`-ffp-contract=off`. The publication property uses `-pthread`. For module
flags and compilation order see [the harness](fuzz/README.md#module-builds).

These are counts of draws or cases. Repeated sources can occur. Each
implementation is checked against the expected value or allowed set.
No result depends on a compiler majority.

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
| `int`, `unsigned int`, `long`, `unsigned long`, `bool`, conversions | [integers](examples/integers.cpp), `assignments` | Conversions, wrap, signed division and remainder, bit operations, comparisons, shift errors and signed overflow |
| Short-circuiting, comma, conditional and assignment order | `scalars`, `scalar_sweep` | `plan_iff`, `select_iff` and `binary_iff`. Potentially conflicting unsequenced accesses may be conservatively rejected. |
| Blocks, if, while, do, for, break, continue | [loops](examples/loops.cpp), `exit_cleanup` | Loop iterations use a fresh scope. Early exits preserve pending cleanups. |
| Direct functions, overload selection, recursion and methods | `combinations`, [argument order](examples/argument_order.cpp) | Declaration identity, reference and value parameters, return values and references. Alternative rules have separate derivations. |
| Arrays, locations, one-past arithmetic, null, casts | [roundtrip](examples/roundtrip.cpp), `pointers` | `pointer_roundtrip`, `pointer_roundtrip_as`, `unspecifiedEq_symm`. Abstract pointer tokens are excluded from exact native comparisons. |
| Dynamic scalar and array allocation, single-record new/delete | [heap](examples/heap.cpp), [heap object](examples/heap_object.cpp) | Successful ordinary allocation, automatic and heap lifetimes, invalid and repeated delete diagnostics |
| Classes with scalar and reference members | [defaults](examples/defaults.cpp), [member addresses](examples/member_addresses.cpp) | Selected constructors, aggregate prefix initialization, default members, natural alignment, `relative_self` and separate bounds |
| Temporaries, copy and move construction, destruction and RAII | [temporary](examples/temporary.cpp), [RAII](examples/raii.cpp), `objects` | Implicit memberwise and explicit special constructors, direct lifetime extension and cleanup on normal and early exit |
| Nested class members | [members](examples/members.cpp), `nested_members` | `fieldPlan_iff`, `fieldActions_append`, `fieldActions_reference` and kernel-checked nested access. Return, break and continue preserve teardown order. |
| Record arrays and completed prefixes | [record array](examples/record_array.cpp), `record_arrays` | `memberActions_last`, kernel-checked array initialization, saved receiver identity, repeated fillers and reverse cleanup |
| Integer exceptions, rethrow and termination | [unwind](examples/unwind.cpp), `partial_construction` | `newException_fresh`, `rethrow_identity`, `failed_constructor_cleanup` and kernel-checked catch. Only int and catch-all handlers in translated programs. |
| Direct, repeated and virtual bases | [inheritance](examples/inheritance.cpp), `base_conversions` | `baseCast_null` and `baseCast_shared`, ignored intermediate virtual initializers and failing base construction |
| Phase-dependent virtual dispatch | [dispatch](examples/dispatch.cpp) | Kernel-checked virtual receiver adjustment, inherited overrides, qualified calls, diamond paths and virtual deletion |
| Floating-point operations and representation | [floating](examples/floating.cpp), `floating_point` | [Integer-based rounding proofs](docs/Float.md), bit checks, subnormals, signed zero and NaN comparison. Finite arithmetic only. |
| Concrete free function template calls | [specialization](examples/specialization.cpp) | Selected mangled definitions preserve substituted reference binding. Lookup and instantiation are trusted to Clang. |
| Constant evaluation | [constant](examples/constant.cpp) | `constantContext_active` and kernel-checked calls in both modes. Private storage, lifetime restrictions and negative translation checks. |
| Interleaved calls in opposing operands | [interleaving](examples/interleaving.cpp), `call_schedules` | [Kernel examples](tests/Choices.lean) derive 1234 and 1324. The native oracle checks membership in 24 permutations. |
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
storage, uninitialized scalar locals, self-referential initializers, most
attributes, promoted compound assignments, indirect calls, switch and goto.
Array-valued fields, general by-value record parameters and returns,
overloaded user operators, copy and move assignment, placement allocation,
allocation failure, class exceptions, downcasts, covariant returns, storage
reuse and general ABI layout are outside the model. See [frontend
limits](docs/Frontend.md) and [memory limits](docs/Memory.md).

No other C++ edition contributes to these totals. The alternative rules
represent selected legal orders. They do not enumerate every possible
interleaving. Passing these tests does not establish C++ conformance or
complete UB detection.

## Measured Step rules

The default passing harness run exercised **89 of 90 fixed-policy rules**
in **97,273 transitions**. The `arrayMissing` guard covers a malformed
array AST that the frontend cannot produce. It has a direct Lean derivation
in [Choices.lean](tests/Choices.lean). The six other zero-count rules are
alternatives. The same file checks all six, including the missed atomic load
and the alternating call order. Counts from `python3 fuzz/coverage.py LOG`
measure rule labels in the serial Rust run, including diagnostics. They do
not measure every branch of a primitive or include hand-built AST proofs.

Rule | Hits
--- | ---:
again | 95
aggregate | 8
alloc | 21
applyBinary | 4029
applyUnary | 2680
arrayAt | 46
arrayDone | 69
arrayFill | 69
arrayFor | 11
arrayIndex | 46
arrayItem | 110
arrayMissing | 0
attachElement | 172
attempt | 125
barrier | 1168
baseCast | 405
baseInit | 323
beginCtor | 1012
binary | 4114
bind | 1501
bindOuter | 137
block | 3488
branch | 394
brk | 18
call | 646
callOrder | 0
cast | 6483
catchException | 109
choose | 728
cleanup | 6
cond | 92
constDecl | 80
construct | 1020
cont | 7
convert | 6462
convertBase | 405
ctorOrder | 0
decl | 1686
deleteObj | 87
destroy | 1672
destroyMembers | 1770
discard | 1629
drop | 2905
endCatch | 89
endObject | 1770
evalField | 1355
expire | 6677
fall | 1472
field | 2214
fieldInit | 1393
finish | 827
fpLit | 123
free | 87
handler | 5
heapObject | 29
initField | 1333
initList | 45
initModule | 24
initUnit | 48
interleave | 0
invoke | 517
isConstant | 58
jump | 3022
leave | 6678
lit | 3930
loop | 44
member | 2218
missPublication | 0
newObj | 96
onePastEq | 0
pack | 45
promote | 49
publish | 11
push | 109
raise | 96
rangeBegin | 11
rangeDone | 10
rangeItem | 30
recordArray | 34
register | 955
replayCalls | 35
restoreConstant | 80
ret | 1414
retVoid | 13
rethrow | 19
rightFirst | 0
seq | 3422
skip | 342
specialization | 161
startArray | 76
terminate | 4
throwValue | 96
unary | 2681
unwindCleanup | 414
var | 7149
virtualCall | 135
