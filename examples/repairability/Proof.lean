import Spec
import Theseus.Interface.Execution
import Theseus.KernelEq

namespace App
open Theseus Theseus.Logic

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

-- Compute every state after n machine steps. Reject incomplete enumeration,
-- early termination and observable rollback events.
private def frontier (p : Program) : Nat → State → Bool × List State
  | 0, s => (true,[s])
  | _+1, .final _ => (false,[])
  | n+1, s@(.live ..) =>
    let (next,full) := successors p 1 s
    let rest := next.map (frontier p n)
    (full && (next.all fun t => (RollbackTrace.observe s t).isEmpty) && rest.all Prod.fst,
      rest.flatMap Prod.snd)

private theorem advance {p : Program} {s t : State} {n : Nat}
    (ok : (frontier p n s).1 = true) (after : ∀ u ∈ (frontier p n s).2, To p u t) :
    To p s t := by
  induction n generalizing s with
  | zero => exact after s (.head _)
  | succ n ih =>
    cases s with
    | final => contradiction
    | live k vs m =>
      simp only [frontier, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at ok
      refine Segment.next (w := []) (v := []) (fun u step => ok.1.2 u
        (successors_complete _ _ _ _ ok.1.1 step)) ?_
      intro u step
      have mem := successors_complete _ _ _ _ ok.1.1 step
      have sub := List.mem_map_of_mem (f := frontier p n) mem
      exact ih (ok.2 _ sub) (fun v hv => after v (List.mem_flatMap.mpr ⟨_,sub,hv⟩))

-- A convenient name for the branch state. Its stack holds the result
-- of the bit mask comparison. All eight orders reach the same state.
private def first (n : Nat) (s : State) : State :=
  Nat.rec s (fun _ t => ((step program t).map Prod.snd).getD t) n

private def branch (x : Nat) (b : Bool) : State :=
  match first 22 (entry x) with
  | .live k _ m => .live k [boolean b] m
  | s => s

-- Theseus converts the operands and the result of & to unsigned 32-bit values.
private def mask (x : Nat) : Int :=
  let m : Int := 2^32
  let prev := ((x : Int) - 1) % m
  (↑(((x : Int) % m).toNat &&& (prev % m).toNat) : Int) % m

private theorem mask_eq (x : Nat) (bound : x < 2^32) (nz : x ≠ 0) :
    mask x = ↑(x &&& (x - 1)) := by
  have fits (n : Nat) (h : n < 2^32) : (n : Int) % 2^32 = n :=
    Int.emod_eq_of_lt (by omega) (by omega)
  unfold mask
  simp only [show (x : Int) - 1 = ↑(x - 1) by omega, fits x bound,
    fits (x - 1) (by omega), Int.toNat_natCast,
    fits (x &&& (x - 1)) (Nat.lt_of_le_of_lt Nat.and_le_left bound)]

theorem matchesSpec (x : Nat) (bound : x < 2^32) :
    (decide (x &&& (x - 1) = 0) && decide (x ≠ 0)) = expected x := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, expected, List.any_eq_true,
    List.mem_range, beq_iff_eq]
  rw [And.comm, Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound, rfl⟩
  · rintro ⟨k, _, hx⟩
    exact ⟨k, hx⟩

private theorem splitAtMask (x : Nat) :
    frontier program 22 (entry x) =
      (true,List.replicate 8 (branch x (mask x == 0))) := by
  run_tac Theseus.closeKernelEq `mask

private theorem accept (x : Nat) :
    Interface.closes program 1 1 64 (branch (x+1) true) = true := by
  run_tac Theseus.closeKernelEq `accept

private theorem reject (x : Nat) :
    Interface.closes program 1 0 64 (branch x false) = true := by
  run_tac Theseus.closeKernelEq `reject

theorem result : Claim program := by
  intro x bound
  apply To.sound
  cases x with
  | zero =>
    apply Interface.closes_sound (arity := 1) (fuel := 64)
    decide +kernel
  | succ x =>
    have nz : x+1 ≠ 0 := by omega
    apply advance (n := 22)
    · rw [splitAtMask]
    · rw [splitAtMask, ← matchesSpec _ bound, mask_eq _ bound nz]
      intro u h
      obtain rfl := (List.mem_replicate.mp h).2
      by_cases yes : (x+1) &&& x = 0
      · simp [yes]
        exact Interface.closes_sound (accept x)
      · have ne : ((↑((x+1) &&& x) : Int) == 0) = false := by simpa using yes
        simp [yes,ne]
        exact Interface.closes_sound (reject _)

end App
