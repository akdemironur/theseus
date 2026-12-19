# Verify an integer reference function

Run these commands at the repository root with the pinned Lean toolchain,
Clang and `sha256sum` on PATH. Python is unnecessary for this workflow.
A clean checkout needs access to Lake's pinned
dependencies on its first build. The proof files use Iris-Lean. The
interpreter and CLI have no Iris import. `Theseus.Logic` provides only
the public rules and tactics. Import a program module separately.
Neither the six supplied inputs nor any linked verification are available
from the public import alone.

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
