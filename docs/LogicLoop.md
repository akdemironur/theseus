# Verifying a counted loop against two implementations

The [assignment version](../tests/fixtures/logic/bump_many.cpp)
and the [prefix version](../tests/fixtures/logic/bump_many_prefix.cpp)
of `bump` have the same contract. The shared [Lean client](../Theseus/Logic/LoopClient.lean)
proves the loop and its caller before either implementation proof is imported.
Both callers return 42. Run the following from the repository root.

```sh
lake build Theseus.Logic.LoopClient
lake env lean Theseus/Logic/LoopClient.lean
lake build Theseus.Logic.LoopLink Theseus.Logic.Results
printf '%s\n' 'import Theseus.Logic.LoopLink' 'open Theseus.Logic' \
  '#check many_spec' '#check many_client' \
  '#print axioms bumpMany_verified' '#print axioms bumpManyPrefix_verified' \
  | lake env lean --stdin
```

## The two contracts

All names below are in `Theseus.Logic`. [Specs.lean](../Theseus/Logic/Specs.lean)
defines the following assertions.

```lean
def BumpSpec (p : Program) : Prop :=
  ∀ γ i k vs m a g n, Fits n → n < 2147483647 →
    Call γ p i "_Z4bumpRi" [0] (.loc a :: vs) m (point γ a g n) k vs
      (intPost γ a g (n+1) (fun out => ∃ b, HasInt m a b n ∧ out = putInt m a b (n+1)))

def ManySpec (p : Program) : Prop :=
  ∀ n count, Fits n → 0 ≤ count → count ≤ 2147483647 → Fits (n+count) →
    CountEffect p "_Z9bump_manyRii" n count (n+count)
```

`point γ a g n` owns the referent at address `a` in generation `g`.
`intPost` requires a value exit, the stated numeric result, the specified
change of storage, an empty observation word and the updated point.
The continuation receives the caller's live state before its next
instruction. `call_frame` or `cpp_frame` adds an arbitrary Iris assertion
to the precondition and every postcondition. A disjoint resource remains
available on return. A second owner of the same cell is inconsistent by
`exclusive`.

[The assignment proof](../Theseus/Logic/Bump.lean) is parameterized by
declaration ID and file. The `reference_bump`, `many_bump` and `restore_bump`
instances check it against all three translated functions. The separate
[prefix proof](../Theseus/Logic/PrefixBump.lean) uses `Eval.preinc` and
the implicit load of the returned glvalue. [Link.lean](../Theseus/Logic/Link.lean)
uses `agreement`, `Triple.lift` and `write_point` to turn either machine
proof into a proof of `BumpSpec`. `assignment_spec` and `prefix_spec`
in [LoopLink.lean](../Theseus/Logic/LoopLink.lean) are the two instances.

## How to use the source rules

Import `Theseus.Logic` or the narrower `Theseus.Logic.LoopSyntax`.
The checked signatures of the shared proofs are

```lean
theorem many_spec {p : Program}
    (source : LoopSyntax p "bump_many" "bump") (bump : BumpSpec p) :
    ManySpec p

theorem many_client_at {p : Program} {n k : Int}
    (source : LoopMainSyntax p "bump_many" n k)
    (domain : Fits n ∧ 0 ≤ k ∧ k ≤ 2147483647 ∧ Fits (n+k) ∧ Fits (n+2*k))
    (loop : ManySpec p) :
    VerifiedMain p (fun z => z = n + 2*k) (fun _ => False)

theorem many_client {p : Program}
    (source : LoopMainSyntax p "bump_many" 38 2) (loop : ManySpec p) :
    VerifiedMain p (fun z => z = 42) (fun _ => False)
```

[LoopSyntax.lean](../Theseus/Logic/LoopSyntax.lean) provides
`cpp_check_loop` for a direct `int f(int& x, int count)` with the body
`while (count > 0) { op(x); --count; } return x;`.
Use `cpp_check_counted_main` for a single-unit main with the body
`int x = N; int c = K; int y = f(x, c); return y + c;` and integer literal
initializers. The source names, argument literals, IDs and locations can
vary. The two tactics extract the declaration IDs and locations, check
that names are distinct where needed and prove equality to the **entire**
translated functions. A change of operator, implicit conversion, function
target or exception specification can cause that equality to fail.
Neither tactic verifies the callee or evaluates main.

The loop proof introduces symbolic `n` and `k`, unpacks the syntax match,
and supplies the expected value of `x` as a function of the remaining count.

```lean
cpp_loop (counted_loop code fits nonneg bound) invariant (fun r => n + k - r)
```

The [derived loop rule](../Theseus/Logic/LoopResources.lean)
`counted_loop` asks for the initial equation at `k.toNat`, the exit
equation at zero and a `RefEffect` for the unary call in every positive
iteration. With `r + 1` iterations remaining, the call must change
`n + k - (r + 1)` into `n + k - r`. After rewriting the latter as the
former plus one, `cpp_apply bump.applyAt` leaves signed range checks.
The client uses `guard_target` to check that the exact overflow obligation
is visible before solving it.

```lean
guard_target = n + k - (↑(r+1) : Int) < 2147483647
cpp_range
```

Here the exit value fits, and a positive iteration has strictly smaller
input. At the lower end, the count bound ensures the input is at least
`n`. When `k = 0`, the test fails immediately. The contract permits
`n = INT_MAX` in that case.

For an increment proved using `cpp_function`, supply
`inc : ∀ n : Int, Fits n → n < 2147483647 → cpp_ref p "bump" [n ↦ n+1] returns n+1`.
The [interface regression](../tests/LogicInterface.lean) shows the full proof.

```lean
cpp_loop (counted_loop_canonical code fits nonneg bound) invariant (fun r => n + k - r)
· omega
· omega
· intro r within
  rw [callee, show n + k - (r : Int) = n + k - (↑(r+1) : Int) + 1 by omega]
  exact inc (n + k - ↑(r+1)) (by cpp_range) (by cpp_range)
```

`RefSpec` requires a singleton scalar representation. In each iteration
`ManyProof.Caller.body_wp` derives this fact from the live cell in the
invariant, including at the first call. Its operation premise and the
corresponding premises of `head_wp` and `call_many` now use
`CanonicalRefEffect`. The original `counted_loop` interface still accepts
`RefEffect` and discards this extra evidence. The return and final cell
must agree for either loop rule.

The [main rule](../Theseus/Logic/CountMain.lean) `counted_main` takes
a `CountEffect`, the two literal range proofs, a range proof for the
sum and a proof of the user's postcondition on that sum. Import
`Theseus.Logic.LoopClient` to use `many_client_at` for arbitrary checked
initializers. The call leaves the referent at `n + k` and returns that
value. Main adds the unchanged count, so its result requires a separate
bound on `n + 2*k`. The fixture client instantiates this theorem at 38
and 2. `Arguments.call2` covers
both evaluation orders. `cpp_call` frames the separate count cell, and
`agreement` recovers its load from the returned frame. Both operand
orders of the sum give 40 + 2. The [link](../Theseus/Logic/LoopLink.lean)
uses `Linked.link` with exactly the same `many_spec` and `many_client`
proofs for both programs. The closed theorems are `bumpMany_verified`
and `bumpManyPrefix_verified`. [Results.lean](../Theseus/Logic/Results.lean)
combines adequacy and the independent execution witnesses.

## Machine side conditions and induction

[Caller](../Theseus/Logic/ManyMemory.lean) packages the address, block,
integers and machine assumptions used by `CountEffect`.

* `Fits` means signed 32-bit representability. The count lies between
  zero and 2147483647, and both the starting and final values fit.
* [HasInt](../Theseus/Logic/Contracts.lean) requires a non-null address
  with index zero, a live one-cell integer block, an initialized value
  and runtime evaluation. For the loop the sparse map must be the singleton
  storing `n` at zero, the shape produced by an initialized scalar local.
  This gives exact memory equality after repeated overwrites.
* The initial block count is below `2^31`. The reference binds directly
  to the caller's address. The callee appends one fresh block for the
  private count. No extra space is needed per iteration.
* The generation of the referent, other blocks, caller scopes and
  pending cleanup obligations are arbitrary. [manyOut](../Theseus/Logic/ManySpec.lean)
  changes only the referent and appends a tombstone for the expired
  parameter. `retire_count` proves the effect of both scope exits.
  `drop_local` relinquishes the count permission.
* The operand stack and argument order are arbitrary provided
  `gather order args = ([.loc a, .num count], vs)`. The resumed stack
  is `.num (n + count) :: vs`.

`ManyProof.Caller.call_many` proves the continuation rule for an
arbitrary invariant function `I : Nat → Int`. At each test
`wp_loop_head` combines `world γ (f.headMem I r)`, the spatial invariant
`f.InvOwn γ I r` and a frame `R`. The spatial invariant is

```lean
⌜(r : Int) ≤ f.count⌝ ∗ point γ f.a f.b.generation (I r) ∗ point γ f.c 0 r
```

The natural index implies nonnegativity. `add_local` uses freshness at
entry. `head_wp` applies the [test rule](../Theseus/Logic/CountedSteps.lean)
for either operand order. `body_wp` frames the count and caller resources
around the abstract call, then `write_count` consumes the private
permission to decrement the positive count. No bound on the number of
machine steps enters the proof. Adequacy concerns arbitrary finite prefixes.

The older [machine proof](../Theseus/Logic/Many.lean)
`many_body : Bump bumpMany → Many` remains available separately.
It uses [To.whileRule](../Theseus/Logic/ManyRules.lean). The Iris client
does not import that proof.
