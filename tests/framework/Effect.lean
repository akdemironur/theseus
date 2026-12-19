import Theseus.Applications.ReferenceDirect
import Theseus.Applications.SignedDirect

/-! The open direct-call clients have no implementation in scope. Matching
    checks the complete contract, including its program and generation. -/
open Theseus Theseus.Applications Theseus.Logic

/-- error: "examples/reference.cpp:4:13": missing contract for "_Z4bumpRi" at value Int.ofNat 40 -/
#guard_msgs in
example (spec : BumpSpec signedProgram) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/-- error: "examples/reference.cpp:4:13": missing contract for "_Z4bumpRi" at value Int.ofNat 40 -/
#guard_msgs in
example (spec : ∀ n, RefEffect reference (refName "other") n (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/-- error: "examples/reference.cpp:4:13": missing contract for "_Z4bumpRi" at value Int.ofNat 40 -/
#guard_msgs in
example (spec : ∀ γ i k vs m a g n,
    Call γ reference i (refName "bump") [0] (.loc a :: vs) m (point γ a g n) k vs
      (intPost γ a (g+1) (n+1) (fun out => ∃ b, HasInt m a b n ∧ out = putInt m a b (n+1)))) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/-- error: "examples/reference.cpp:4:13": ambiguous contracts for "_Z4bumpRi" at value Int.ofNat 40 (2 matches) -/
#guard_msgs in
example (s : BumpSpec reference)
    (t : ∀ n, RefEffect reference (refName "bump") n (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

def Limited (bound : Int) : Prop :=
  ∀ γ i k vs m a g n, n < bound →
    Call γ reference i (refName "bump") [0] (.loc a :: vs) m (point γ a g n) k vs
      (intPost γ a g (n+1) (fun out => ∃ b, HasInt m a b n ∧ out = putInt m a b (n+1)))

/--
error: unsolved goals
case «examples/reference.cpp:4:13»
spec : Limited 40
⊢ Int.ofNat 40 < 40
-/
#guard_msgs in
example (spec : Limited 40) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

-- A contextual side condition must remain universally quantified.
example (P : Memory → Prop) (permit : ∀ m, P m)
    (spec : ∀ γ i k vs m a g n, P m →
      Call γ reference i (refName "bump") [0] (.loc a :: vs) m (point γ a g n) k vs
        (intPost γ a g (n+1) (fun out => ∃ b, HasInt m a b n ∧ out = putInt m a b (n+1)))) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client
  intro γ i k vs m a g
  exact permit m
