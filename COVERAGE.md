# Feature and proof coverage

Recorded on 2026-12-18 for C++20 on x86-64 Linux, with Lean 4.37.1, GCC 15.2.0,
Clang 22.1.2 and Ephyra 0.0.1. Reproduce from a fresh checkout with
`EPHYRA_SEED=20261218 scripts/check.sh --fuzz`. See
[the proof boundary](DESIGN.md) and [the disagreement log](DISAGREEMENTS.md).

## What ran

| Check | Result |
| --- | --- |
| Native build and Lean kernel checks | Clean build passed. All 24 audited results used only standard Lean axioms. |
| Frontend | 32 checks passed, covering AST contents, lifetime, classes and located rejections. |
| Storage | 58 Lean guards passed, including lifetime extension, deletion and pointer round trips. |
| CLI | 13 examples, 5 saved regressions, 4 fuel or trace checks and 25 other probes passed. |
| Differential suite | 216 generated draws and 19 fixed scalar cases passed. Each of 235 programs ran in Lean and on GCC and Clang at both `-O0` and `-O2`, for 940 native executions. |
| UB diagnostics | 14 separate Rust checks passed without running UB natively. Additional UB probes live in the frontend, memory and CLI suites. |
| Generator validation | Six 10,000-draw macro checks, six 4,096-draw generator checks and six 4,096-draw shrinker checks passed. The small literal generator covered all 256 distinct inputs. |
| Replay | The repaired member-layout failure passed at seed 20261218, iteration 0. |
| Strict compiler reproducers | Both separately invoked prefix-increment checks reproduced D1 on GCC. Neither result counts as a passing comparison. |
| Supplemental campaign | 384 draws at seed 8731209 passed, for 1,536 more native executions. Counts below exclude this run. |

The default Rust run reports 19 passing tests and 8 ignored. The script
runs the six ignored generator checks separately. The other two are the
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
| Parameterless `int main()`, one translation unit | [return](examples/return.cpp), `fallthrough` | Explicit result and implicit zero, including zero fuel at a final state |
| Initialized locals, shadowing, assignment, references | [reference](examples/reference.cpp), [value](examples/value.cpp) | `reference_alias` and `load_write`. The two CLI regressions must produce 82 and 81. |
| `int`, `unsigned int`, `long`, `unsigned long`, `bool`, conversions | [integers](examples/integers.cpp), `assignments` | Conversions, wrap, signed division and remainder, bit operations, comparisons, shift errors and signed overflow |
| Short-circuiting, comma, conditional and assignment order | `scalars`, `scalar_sweep` | `plan_iff`, `select_iff` and `binary_iff`. Potentially conflicting unsequenced accesses may be conservatively rejected. |
| Blocks, if, while, do, for, break, continue | [loops](examples/loops.cpp), `exit_cleanup` | Loop iterations use a fresh scope. Early exits preserve pending cleanups. |
| Direct functions, overload selection, recursion and methods | `combinations`, [argument order](examples/argument_order.cpp) | Declaration identity, reference and value parameters, return values and references. Alternative rules have separate derivations. |
| Arrays, locations, one-past arithmetic, null, casts | [roundtrip](examples/roundtrip.cpp), `pointers` | `pointer_roundtrip`, `pointer_roundtrip_as`, `unspecifiedEq_symm`. Abstract pointer tokens are excluded from exact native comparisons. |
| Dynamic scalar and array allocation, single-record new/delete | [heap](examples/heap.cpp), [heap object](examples/heap_object.cpp) | Successful ordinary allocation, automatic and heap lifetimes, invalid and repeated delete diagnostics |
| Classes with scalar and reference members | [defaults](examples/defaults.cpp), [member addresses](examples/member_addresses.cpp) | Selected constructors, aggregate prefix initialization, default members, natural alignment, `relative_self` and separate bounds |
| Temporaries, copy and move construction, destruction and RAII | [temporary](examples/temporary.cpp), [RAII](examples/raii.cpp), `objects` | Implicit memberwise and explicit special constructors, direct lifetime extension and cleanup on normal and early exit |
| Fuel, fault reporting and outcomes | `tests/cli.py`, `tests/Audit.lean` | `exhausted` counts the exact live prefix. `initial_sound`, `run_complete`, `deterministic_complete` and `unique_complete` state the correspondence guarantees. |
| Clang translation and native execution | `tests/frontend.lean`, `tests/cli.py` | Tested outside the proof boundary |

## Exclusions

This is a bounded subset. It excludes multi-unit linking, externally defined
functions, program I/O, declarations from headers, global and static storage,
volatile objects, general cv-qualified storage, uninitialized scalar locals,
self-referential initializers, most attributes, mixed promoted compound
assignments, indirect calls, switch and goto. It also excludes nested class
or array members, record arrays, general by-value record parameters and
returns, overloaded operators, copy and move assignment, placement allocation,
allocation failure, exceptions, storage reuse and general ABI layout.
See [frontend limits](docs/Frontend.md) and [memory limits](docs/Memory.md).
The alternative rules model selected legal orders. They do not enumerate
all possible subexpression interleavings. Passing cases do not imply full
C++20 conformance or complete UB detection.

## Measured Step rules

The default passing harness run exercised **50 of 50 fixed-policy rules**
in **17,147 transitions**, including the UB probes. The counts below come
from `python3 fuzz/coverage.py LOG` on the serial Rust test output. They
measure top-level rule labels, not every branch in a primitive or the space
of C++ programs. The four zero-count rules add alternatives to the
relation. [Choices.lean](tests/Choices.lean) constructs all four and checks
the two postfix argument results and the interpreter's pointer choice.

Rule | Hits
--- | ---:
again | 37
alloc | 21
applyBinary | 1065
applyUnary | 528
beginCtor | 89
binary | 1112
bind | 419
block | 590
branch | 157
brk | 9
call | 96
callOrder | 0
cast | 1326
choose | 257
cleanup | 13
cond | 5
construct | 89
cont | 2
convert | 1322
ctorOrder | 0
decl | 420
deleteObj | 30
destroy | 89
discard | 412
drop | 543
endObject | 89
expire | 1061
fall | 175
field | 325
fieldInit | 157
finish | 235
free | 30
heapObject | 8
initField | 157
initList | 21
invoke | 96
jump | 289
leave | 1061
lit | 1083
loop | 14
member | 325
newObj | 29
onePastEq | 0
pack | 21
promote | 8
push | 8
register | 89
ret | 287
retVoid | 13
rightFirst | 0
seq | 572
skip | 161
unary | 528
var | 1674
