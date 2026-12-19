import Theseus.Applications.ReferenceClientAdapter
import Theseus.Applications.SignedClient

/-! Open contracts only. The message checks pin the source sites of failures.
    A separate witness refutes the wrong result in Applications.ClientResults. -/
open Theseus Theseus.Applications Theseus.Logic

/-- error: "examples/reference.cpp:4:13": missing contract for "_Z4bumpRi" at value Int.ofNat 40 -/
#guard_msgs in
example : VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/-- error: "examples/reference.cpp:4:13": missing contract for "_Z4bumpRi" at value Int.ofNat 40 -/
#guard_msgs in
example (s : ∀ n : Int, cpp_ref reference "other" [n ↦ n+1] returns (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/-- error: "examples/reference.cpp:4:13": missing contract for "_Z4bumpRi" at value Int.ofNat 40 -/
#guard_msgs in
example (s : ∀ n : Int, cpp_ref signedProgram "bump" [n ↦ n+1] returns (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/-- error: "examples/reference.cpp:4:13": ambiguous contracts for "_Z4bumpRi" at value Int.ofNat 40 (2 matches) -/
#guard_msgs in
example (s t : ∀ n : Int, cpp_ref reference "bump" [n ↦ n+1] returns (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/--
error: unsolved goals
case «examples/reference.cpp:4:13»
s : ∀ (n : Int), Fits n → n < 40 → RefSpec reference "bump" n (n + 1) (n + 1)
⊢ Int.ofNat 40 < 40
-/
#guard_msgs in
example (s : ∀ n : Int, Fits n → n < 40 →
    cpp_ref reference "bump" [n ↦ n + 1] returns (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

/--
error: unsolved goals
case «tests/framework/signed.cpp:10:10»
s : ∀ (n : Int), Fits n → Fits (n - 1) → RefSpec signedProgram "lower" n (n - 1) (n - 1)
⊢ Int.ofNat 20 = Int.ofNat 21
-/
#guard_msgs in
example (s : ∀ n : Int, Fits n → Fits (n-1) →
    cpp_ref signedProgram "lower" [n ↦ n - 1] returns (n - 1)) :
    VerifiedMain signedProgram (· = 21) (fun _ => False) := by
  cpp_client

-- An arbitrary domain condition can be proved after the automatic pass.
example (P : Int → Prop) (permit : ∀ n, n = 40 → P n)
    (s : ∀ n : Int, P n → cpp_ref reference "bump" [n ↦ n + 1] returns (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client
  change P 40
  exact permit 40 rfl

-- Or pause at a call and resolve its premise before resuming the continuation.
example (P : Int → Prop) (permit : ∀ n, n = 40 → P n)
    (s : ∀ n : Int, P n → cpp_ref reference "bump" [n ↦ n + 1] returns (n+1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_main
  cpp_local x
  cpp_client_call
  rotate_left
  · exact permit 40 rfl
  cpp_client_run
