# Feature and proof coverage

Recorded on 2026-12-18 for C++20 on x86-64 Linux, with Lean 4.37.1, GCC 15.2.0,
Clang 22.1.2 and Ephyra 0.0.1. Reproduce from a fresh checkout with
`EPHYRA_SEED=20261218 scripts/check.sh --fuzz`. See
[the proof boundary](DESIGN.md) and [the disagreement log](DISAGREEMENTS.md).

## What ran

| Check | Result |
| --- | --- |
| Native build and Lean kernel checks | Clean build passed. All 38 audited results used only standard Lean axioms. |
| Frontend | 62 checks passed, covering AST contents, lifetime, classes and located rejections. |
| Storage | 107 Lean guards passed, including lifetime extension, deletion and pointer round trips. |
| CLI | 18 examples, 6 saved regressions, 4 fuel or trace checks and 34 other probes passed. |
| Differential suite | 544 generated draws and 19 fixed scalar cases passed. Each of 563 programs ran in Lean and on GCC and Clang at both `-O0` and `-O2`, for 2,252 native executions. |
| UB diagnostics | 30 separate Rust checks and five termination checks passed without executing those programs natively. Additional UB probes live in the frontend, memory and CLI suites. |
| Generator validation | Eleven 10,000-draw macro checks and the generator and shrinker checks passed. The small literal generator covered all 256 distinct inputs. |
| Replay | The repaired member-layout failure passed at seed 20261218, iteration 0. |
| Strict compiler reproducers | Both separately invoked prefix-increment checks reproduced D1 on GCC. Neither result counts as a passing comparison. |
| Supplemental campaign | 384 draws at seed 8731209 passed, for 1,536 more native executions. Counts below exclude this run. |

The default Rust run reports 36 passing tests and 13 ignored. The script
runs the eleven ignored generator checks separately. The other two are the
strict D1 reproducers. Reproduce the supplemental run with

```sh
EPHYRA_SEED=8731209 EPHYRA_TESTS=64 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- scalars objects pointers assignments combinations member_layout --test-threads=3 --nocapture
```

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
| Fuel, fault reporting and outcomes | `tests/cli.py`, `tests/Audit.lean` | `exhausted` counts the exact live prefix. `initial_sound`, `run_complete`, `deterministic_complete` and `unique_complete` state the correspondence guarantees. |
| Clang translation and native execution | `tests/frontend.lean`, `tests/cli.py` | Tested outside the proof boundary |

## Exclusions

This is a bounded subset. It excludes multi-unit linking, externally defined
functions, program I/O, declarations from headers, global and static storage,
volatile objects, general cv-qualified storage, uninitialized scalar locals,
self-referential initializers, most attributes, mixed promoted compound
assignments, indirect calls, switch and goto. It also excludes array-valued
fields, general by-value record parameters and
returns, overloaded operators, copy and move assignment, placement allocation,
allocation failure, class exceptions, downcasts, covariant virtual returns,
storage reuse and general ABI layout.
See [frontend limits](docs/Frontend.md) and [memory limits](docs/Memory.md).
The alternative rules model selected legal orders. They do not enumerate
all possible subexpression interleavings. Passing cases do not imply full
C++20 conformance or complete UB detection.

## Measured Step rules

The default passing harness run exercised **73 of 75 fixed-policy rules**
in **76,668 transitions**. The `aggregate` rule was reached in the kernel
example but missed by this generator sample. The `arrayMissing` guard covers
a malformed AST and has a separate derivation in [Choices.lean](tests/Choices.lean).
The four alternative rules have independent derivations there. Counts from
`python3 fuzz/coverage.py LOG` measure rule labels, including diagnostics.
They do not measure every branch in a primitive.

Rule | Hits
--- | ---:
again | 66
aggregate | 0
alloc | 21
applyBinary | 3173
applyUnary | 2401
arrayDone | 69
arrayFill | 69
arrayItem | 110
arrayMissing | 0
attachElement | 172
attempt | 113
barrier | 1152
baseCast | 405
baseInit | 323
beginCtor | 971
binary | 3232
bind | 1044
bindOuter | 114
block | 2701
branch | 257
brk | 13
call | 302
callOrder | 0
cast | 4836
catchException | 97
choose | 422
cleanup | 6
cond | 16
construct | 971
cont | 6
convert | 4822
convertBase | 405
ctorOrder | 0
decl | 1205
deleteObj | 87
destroy | 1552
destroyMembers | 1650
discard | 1367
drop | 2606
endCatch | 77
endObject | 1650
evalField | 1306
expire | 5173
fall | 1419
field | 2101
fieldInit | 1352
finish | 563
free | 87
handler | 5
heapObject | 29
initField | 1284
initList | 21
invoke | 165
jump | 788
leave | 5174
lit | 2993
loop | 27
member | 2105
newObj | 96
onePastEq | 0
pack | 21
promote | 41
push | 8
raise | 84
recordArray | 34
register | 906
ret | 799
retVoid | 13
rethrow | 19
rightFirst | 0
seq | 2818
skip | 235
startArray | 76
terminate | 4
throwValue | 84
unary | 2402
unwindCleanup | 366
var | 5452
virtualCall | 135
