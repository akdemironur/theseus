# Verify an integer reference function

Run these commands at the repository root with the pinned Lean toolchain,
Clang and `sha256sum` on PATH. Python is unnecessary for this workflow.
A clean checkout needs access to Lake's pinned
dependencies on its first build. The proof files use Iris-Lean. The
interpreter and CLI have no Iris import. `Theseus.Logic` provides only
the public rules and tactics. Import a program module separately.
Start with the single-file example below or go directly to
[verifying a new header and its callers](#verify-a-new-header-and-its-callers).

## Import and recheck

```sh
lake build theseus Theseus.Logic
.lake/build/bin/theseus import examples/reference.cpp /tmp/Reference.lean --name Demo.program --write
.lake/build/bin/theseus import examples/reference.cpp /tmp/Reference.lean --name Demo.program
lake env lean --root=/tmp -o /tmp/Reference.olean /tmp/Reference.lean
printf '%s\n' 'import Theseus.Logic' 'import Reference' '#check Demo.program' | LEAN_PATH=/tmp lake env lean --stdin
```

The [native importer](../Theseus/Frontend/Import.lean) writes the
`Demo.program` definition. You provide the specification and proofs.
The last two commands build the generated module and show how a separate
client can import it from outside the source tree.

For a new program, replace the input path, use a new module path such as
`Theseus/MyInput.lean`, and choose a Lean name such as `Demo.program`.
Run the same two `theseus import` commands and `lake build Theseus.MyInput`.
Import `Theseus.Logic` and `Theseus.MyInput` in your proof. No registry
is involved. Keep the spelling of the input path stable because source
locations are part of the term. Run the check without `--write` before
building a client. It compares the source digest and the exact generated
file, repeats translation, and has Lean check the fresh term by reflexivity.
A source edit, even a trailing comment, invalidates the old file. Review
any change before refreshing with `--write`. Lake alone cannot see C++ edits.
Existing modules from the previous Python importer can be checked in
place. A refresh updates their generator comment. The importer refuses
to overwrite an unrelated file.

Clang, the JSON frontend, printing and consistent declaration ID renaming
are trusted for the correspondence to C++. The proof concerns the printed
`Theseus.Program` under the single-threaded C++20 LP64 model.

## Prove the body, then the caller

Open [Tutorial.lean](../Theseus/Logic/Tutorial.lean). It uses the checked
registry copy named `reference` of the [same input](../examples/reference.cpp).
For your own import substitute your Lean name. Here is the complete body
proof in namespace `Theseus.Logic.Tutorial`.

```lean
def Spec (p : Program) : Prop :=
  ∀ n : Int, Fits n → n < 2147483647 →
    cpp_ref p "bump" [n ↦ n+1] returns n+1

theorem implementation : Spec reference := by
  intro n range upper
  cpp_function
  cpp_store
  · guard_target = Fits (n + 1)
    cpp_range
  cpp_return <;> rfl
```

The two expressions after the arrow and `returns` give the final
referent and the returned integer independently. `RefSpec` universally
quantifies over the caller and the address and generation of a live
initialized writable int. It requires the singleton scalar representation
produced by local initialization. It passes an exclusive `point` and
returns that permission at the same generation. A successful specification
allows a normal value exit with no destructor observations. The caller
keeps its own disjoint resources through `RefSpec.frame`.

`cpp_function` checks the actual free function, parameter passing and
body. `cpp_store` checks the assignment, loads, literal, both orders of
addition and the write. The resulting range obligation is the one
checked by `guard_target`. Remove the upper bound and `cpp_range` can
no longer prove it. `cpp_return` checks the returned expression and
asks for the store and result equalities.

```lean
theorem caller (spec : Spec reference) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_main
  cpp_local x
  cpp_use (spec 40 (by cpp_range) (by cpp_range))
  cpp_finish

theorem verified : VerifiedMain reference (· = 82) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)
```

The caller uses only the contract. `cpp_local` introduces a logical
handle for the next initialized scalar. `cpp_use` checks the next call
and initializes its result variable. Repeat `cpp_use (spec ...)` for
each consecutive call on the same referent, giving its new value as
the next precondition. The second call may use another unary contract.
A stale value fails the check. `cpp_finish` proves the remaining return
and scope exits. `Linked.extend` accepts a proof from the preceding
environment. `Linked.close` discharges those assumptions by induction.
Ordinary theorem application also links a closed contract to its caller.

## Change the computation

* For `if (x < C) x = E; else x = F;` use `cpp_if h`, then in each
  branch use `cpp_store`, solve the arithmetic goals with `cpp_range`
  or a supplied mathematical proof, and call `cpp_return`. If the
  specification uses a function defined by cases, `simp [myFunction,h]`
  selects its equation. A missing else gives a skip, also handled by
  `cpp_store`. Further assignments can follow a branch. For standalone
  `++x`, `x++`, `--x` and `x--`, use `cpp_store` and prove the new
  value fits. For `return ++x;` use `cpp_return` followed by `cpp_range`.
  [LogicInterface.lean](../tests/LogicInterface.lean) checks the latter
  proof and its overflow obligation. For `return x++;` specify
  `[n ↦ n+1] returns n`. Here `cpp_return` asks for `Fits (n+1)`, the
  store equality and the result equality. The [postfix regression](../tests/logic_import.py)
  checks all three and reads the new value again in the caller.
* For a second local named `reserve`, issue `cpp_local reserve` when
  reaching that declaration. Use `cpp_use (spec ...) framing reserve`.
  Aliasing the referent fails the disjointness check. To frame a user
  predicate use `cpp_use (spec ...) framing reserve as pack` with
  `pack : Source.Represents MyRep value`. This requires both Iris
  entailments between `point γ a g value` and `MyRep γ a g value` at
  each location. In a `noncomputable section` use `open Iris Iris.BI`
  and `local bi (IProp CppGF)`. An example assertion is
  `iprop(⌜0 ≤ n⌝ ∗ point γ a g n)`. At a nonnegative value the forward
  proof uses `iintro H`, `iframe`, `ipureintro` and the bound. The
  reverse proof uses `iintro ⟨-,H⟩` and `iexact H`. The full call rule
  also accepts arbitrary disjoint Iris assertions with `cpp_frame`.
  Select your frame on the first call. Subsequent calls automatically
  carry the same predicate and the same lifetime of the referent.
  On a direct return, `cpp_finish` uses the returned permission to read
  the framed local. For manual reasoning, use `cpp_recover h` after the
  last call to expose the live cell and its unchanged generation.
  The [path test](../tests/logic_import.py) checks two calls, rejection
  of a stale precondition, and a return using both results and the frame.
* Start with [the loop client](../Theseus/Logic/LoopClient.lean) for
  an explicit invariant. [The loop guide](LogicLoop.md) explains
  `cpp_check_loop`, `cpp_loop`, the count cell and the arithmetic bounds.
  Use `cpp_apply` for an open source rule. See the
  [abstract method client](../Theseus/Logic/CounterClient.lean).
  At a general call boundary `cpp_call spec with R` introduces the
  postcondition and frame. For an `exits` postcondition,
  `cpp_exits spec with R` separates the normal and raised cases.
  [Restore](LogicRestore.md) shows the full cleanup and handler proof.

## Scope and checks

The scalar tactics handle a global non-virtual, potentially throwing
`int f(int&)` with an ordinary block, assignments to the parameter,
comparisons `<`, `>`, `<=`, `>=`, single-assignment branch arms and a final
return. Read-only expressions use int literals, variable loads and
checked `+`, `-`, `*` in the ordinary two-order fragment. General
nonlinear bounds may need manual proofs. Main uses literal int declarations,
a sequence of unary calls initializing distinct int results from the
same referent, and a read-only return. Select at most one framed local
with the scalar tactics. Additional result declarations after the calls
may use literals. Large concrete terms may require raising
`maxHeartbeats` for the caller proof. More complex
functions use the lower-level source rules and require additional
evidence for ownership, allocation, cleanup and scheduling. These tactics
do not cover general C++, recursion or concurrency.

```sh
lake build Theseus.Logic.Tutorial
lake env lean tests/LogicInterface.lean
lake build Theseus.Logic.Results
printf '%s\n' 'import Theseus.Logic.Tutorial' 'import Theseus.Logic.Results' \
  'open Theseus.Logic' '#check adequacy' '#check Tutorial.verified' \
  '#print axioms Tutorial.verified' '#check reference_exact' | lake env lean --stdin
```

`adequacy verified s path` gives progress or the permitted outcome at
every finite prefix. `verified.only path` excludes all other outcomes.
Execution existence is separate. In a separate witness file, import
the public module and the translation, open `Theseus`, set
`set_option maxRecDepth 32768` and prove
`OutcomeOf program (.normal answer)` using
`initial_sound (fuel := 250) (by rfl)` when that bound suffices.
Combine the two implications to obtain an exact set of outcomes. No
termination of every execution is claimed.

The reflexivity proof uses only kernel reduction and needs no equality
instance for `Outcome`. The [first independent proof](../Theseus/Trial/Client.lean)
shows `cpp_if` and a framed user predicate, and its
[witness](../Theseus/Trial/Witness.lean) uses the public interface alone.

```sh
.lake/build/bin/theseus import Theseus/Trial/penalty.cpp Theseus/Trial/Program.lean --name Theseus.Trial.program
lake build Theseus.Trial.Client Theseus.Trial.Witness
```

## Verify a new header and its callers

The [header](../examples/library/award.hpp) adds three points to a score
passed by reference. It returns a bonus equal to twice the new score.

```cpp
#pragma once

inline int award(int& score) {
  score = score + 3;
  return score * 2;
}
```

The [first caller](../examples/library/points.cpp) adds the bonus to
the score after the call.

```cpp
#include "award.hpp"

int main() {
  int score = 11;
  int bonus = award(score);
  return score + bonus;
}
```

### Import the two files separately

Use the files above at their repository paths. Generate both terms in a
fresh directory, then run the importer again in read-only mode. The last
two commands compare them to the terms used by the proofs.

```sh
lake build theseus Theseus.Logic
cli=.lake/build/bin/theseus
header=examples/library/award.hpp
src=examples/library/points.cpp
dst=$(mktemp -d)
ns=Theseus.Library.Tutorial
"$cli" import "$header" "$dst/Library.lean" --name "$ns.library" --library --write
"$cli" import "$src" "$dst/Program.lean" --name "$ns.program" --link "$header" --write
"$cli" import "$header" "$dst/Library.lean" --name "$ns.library" --library
"$cli" import "$src" "$dst/Program.lean" --name "$ns.program" --link "$header"
cmp "$dst/Library.lean" Theseus/Library/Tutorial/Library.lean
cmp "$dst/Program.lean" Theseus/Library/Tutorial/Program.lean
```

For a new project, choose new module paths and names and point
`--write` at the new Lean source files. Keep a stable relative path to
each C++ file. The [header import](HeaderImport.md) uses Clang to select
the actual definition, normalizes declaration identities and records
translation flags and source digests. The importer checks the including
translation unit using the same header. In Lean,
[`Header.Linked`](../Theseus/Header.lean) requires the complete definition
to be present at the start of the executable's definitions and checks
uniqueness. The library needs no `main`.

### State the contract and verify the client

The [contract](../Theseus/Library/Tutorial/Contract.lean) imports just
`Theseus.Logic`. Write the snippets in the namespace
`Theseus.Library.Tutorial` with `open Logic`.

```lean
def Spec (p : Program) : Prop :=
  ∀ n : Int, Fits n → Fits ((n + 3) * 2) →
    cpp_ref p "award" [n ↦ n + 3] returns (n + 3) * 2
```

`Fits` imposes the model's signed 32-bit bounds. A representable double
also implies that the intermediate sum fits. `cpp_ref` requires the
exclusive scalar permission described above. The caller recovers it at
the updated value, with the same address and generation.

[ClientSyntax](../Theseus/Library/Tutorial/ClientSyntax.lean) describes
the two declarations and return statement using the path `file` and the
literal `n`. `Entry` compares these statements to the actual initial
state, including the callee name, the reference argument and the final read.
The [open client](../Theseus/Library/Tutorial/Client.lean) imports that
description and can be built before the header proof.

```lean
theorem caller {p : Program} {file : String} {n : Int}
    (entry : Entry p file n) (input : Fits n) (total : Fits ((n + 3) * 3))
    (spec : Spec p) : VerifiedMain p (· = (n + 3) * 3) (fun _ => False) := by
  refine Source.Main.begin entry ?_
  refine Source.Main.declare rfl (by rw [input_literal input]; rfl) ?_
  intro score
  cpp_use (spec n input (by cpp_range))
  cpp_finish
```

The explicit declaration rule lets `input_literal` justify conversion of
a symbolic literal. The bound on the total implies that the bonus fits.
`cpp_use` applies the contract to the variable passed by reference.
`cpp_finish` uses the updated score and the separately returned bonus
to prove the final addition and scope exit.

### Prove the header body once

The [implementation](../Theseus/Library/Tutorial/Body.lean) imports the
contract, the generated library and `Theseus.Header`. It needs no
particular executable. `link.function` transfers a lookup proved by
reflexivity on the header to the program that will execute the call.

```lean
theorem implementation {p : Program} (link : Header.Linked library p) : Spec p := by
  intro n input doubled
  refine RefSpec.prove (link.function rfl) (by decide) rfl ?_
  cpp_store
  · cpp_range
  cpp_return <;> first | rfl | exact doubled
```

`RefSpec.prove` also checks the parameter convention and direct dispatch.
`cpp_store` proves the write and `cpp_return` checks multiplication using
the new value. Both rules account for every modeled evaluation order.

### Link, check reachability and refute the old score

In [Link](../Theseus/Library/Tutorial/Link.lean) both source premises
are checked on the imported terms.

```lean
theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem entry : Entry program "examples/library/points.cpp" 11 := rfl

theorem verified : VerifiedMain program (· = 42) (fun _ => False) :=
  caller entry (by cpp_range) (by cpp_range) (implementation linked)

theorem safe : NormalResult program 42 := verified.normal
```

`safe` covers every finite prefix under `Step program .all`.
[Witness](../Theseus/Library/Tutorial/Witness.lean) independently shows
that a run returning 42 exists. This matters for a deliberate error.
Using the old score would predict 11 + 28 = 39. In
[Results](../Theseus/Library/Tutorial/Results.lean), even a candidate
proof of this postcondition would have to accept the actual run.

```lean
theorem reject_old_score : ¬ Logic.VerifiedMain program (· = 39) (fun _ => False) := by
  intro bad
  have conflict := bad.only witness
  cases conflict
```

For [a second caller](../examples/library/points_more.cpp) keep the same
shape and change the literal to 21. Import the new translation and prove
`more_linked` and `more_entry` with the new path and value. Apply the
same `caller` and `implementation` to derive `more_verified`. The new
result is 24 + 48 = 72. A change in caller syntax would also need a
matching `Entry` and caller proof. The header proof remains reusable.

```sh
lake build Theseus.Library.Tutorial.Client
.lake/build/bin/theseus import examples/library/points_more.cpp Theseus/Library/Tutorial/More.lean --name Theseus.Library.Tutorial.more --link examples/library/award.hpp
lake build Theseus.Library.Tutorial.Results
printf '%s\n' 'import Theseus.Library.Tutorial.Results' 'open Theseus.Library.Tutorial' \
  '#check safe' '#check more_safe' '#check exact_result' '#check more_exact_result' \
  '#print axioms reject_old_score' | lake env lean --stdin
python3 scripts/logic_tutorial.py --clean
```

The last command checks both examples and the independent applications
in a temporary project. It copies pinned dependency sources, builds
without cached artifacts, regenerates all three header example imports,
checks their committed copies and compares fixed and complete execution
with 42 and 72. The symbolic theorems stay independent of those searches.
