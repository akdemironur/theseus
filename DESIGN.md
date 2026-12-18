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
`break` and `continue`. User calls, recursion and destructors take ordinary
machine steps. Fuel counts administrative transitions as well as evaluations.

The relation is defined before [the executable machine](Theseus/Machine.lean)
in the import graph. Its rules do not call `step`, `dispatch` or `run`.
`BinaryPlan`, `Select` and `BinaryResult` specify sequencing, branching and
the application of a primitive through inductive premises. Other rules use
shared, total semantic operations, including numeric conversions, storage,
binding, continuation manipulation and fault handling. A change to these
operations changes the specification. The correspondence proofs alone
cannot expose an incorrect shared primitive. This is why memory lemmas,
independent result oracles and differential examples all matter.

## Which evaluation orders and theorem assumptions apply?

[CompCert Cexec](https://compcert.org/doc/html/compcert.cfrontend.Cexec.html)
enumerates candidate transitions. Its soundness theorem accounts for a
possible world failure, and completeness requires a trace possible in the
world. Theseus is closed to external calls, volatile accesses and program I/O.
There is no external world parameter. It has explicit fault outcomes and a
single executable schedule.

* `Step p .all` permits either whole-operand order for ordinary binary
  arithmetic and comparisons. It also permits permutations of indexed
  arguments, keeping a member call's receiver first. The interpreter takes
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
  rule. The CLI chooses unequal. Sibling members have a separate comparison
  model below.
* `Step p .fixed` retains the same rules with the discretionary choices
  fixed. The unrestricted model does not enumerate arbitrary interleavings
  inside two unsequenced operand evaluations. For example, two calls on each
  side of a sum can admit more schedules than the two whole-operand orders.
  A diagnostic describes the chosen path. The tool neither searches all
  schedules nor certifies absence of UB on other paths.

## What exactly did Lean check?

| Result | Meaning |
| --- | --- |
| `step_sound`, `initial_sound` | Each labeled executable transition has a derivation under either policy. A reported core outcome has a finite derivation from the initial state under the unrestricted rules. |
| `progress`, `final_no_step` | Each live state can step, including to a fault. No final state steps. |
| `step_complete`, `fixed_deterministic` | Every fixed transition is reproduced and its successor is unique, for all states. |
| `run_sound`, `run_complete` | A successful run reaches a final state. Each finite terminating fixed derivation is reproduced for every sufficiently large fuel bound. |
| `reachable_complete`, `deterministic_complete` | If every unrestricted reachable state has at most one successor, the converse holds there and every unrestricted terminating result is reproduced. |
| `terminates`, `unique_complete` | A weaker uniqueness condition suffices if all schedules terminate. Accessibility of the unrestricted successor relation plus one common final outcome implies eventual reproduction. |
| `exhausted` | Running out of fuel means exactly that many fixed transitions lead to a live state. There is no inference about divergence. |

Successor uniqueness is stronger than outcome uniqueness. Even swapping the
two literals of a sum can change the continuation without changing the answer.
The two completeness statements make the different hypotheses explicit.
[The audit](tests/Audit.lean) also checks the equivalence lemmas for the three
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
allocation identifiers, element indices and owned scalar member objects.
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
No inheritance algorithm or construction-time dispatch rule has been imported.
[The roadmap](ROADMAP.md) separates these future questions.
