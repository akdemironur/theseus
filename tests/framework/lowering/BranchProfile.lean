import tests.framework.lowering.Profile

/-! Reach a branch from a symbolic start. Check both operand orders up to the
same instruction, stack, store and output of the comparison. Specializing its
Boolean requires proof of the exact value on the real stack. -/
namespace Theseus.Framework.Lower.Profile

def joined : List Nat → Config → Prop
  | [], _ => True
  | n :: ns, s =>
    edge .left n s = some (cut n s) ∧ edge .right n s = some (cut n s) ∧ joined ns (cut n s)

def last : List Nat → Config → Config
  | [], s => s
  | n :: ns, s => last ns (cut n s)

def duration : List Nat → Nat
  | [] => 0
  | n :: ns => duration ns + n + 1

variable {s : Config} {a b : Nat} {ns : List Nat} {out : Outcome}

theorem past (ok : joined ns s) (tail : Profile (last ns s) out a b) :
    Profile s out (a + duration ns) (b + duration ns) := by
  induction ns generalizing s with
  | nil => exact tail
  | cons n ns ih =>
    rw [joined] at ok
    have rest := ih ok.2.2 tail
    simpa only [duration,Nat.add_assoc] using join n _ _ ok.1 ok.2.1 rest

def flag : Config → Option Value
  | .live (.branch .. :: _) (v :: _) _ => some v
  | _ => none

def put (b : Bool) : Config → Config
  | .live pc (_ :: vs) m => .live pc (boolean b :: vs) m
  | s => s

theorem sameSlot {b : Bool} (eq : flag s = some (boolean b)) : put b s = s := by
  unfold flag at eq
  split at eq
  · cases Option.some.inj eq; rfl
  · contradiction

/-- A predicted result and exact transition count measured from the body entry. -/
def Rest (s : Config) (spent : Nat) (goal : Int × Nat) :=
  spent ≤ goal.2 ∧ Profile s (.normal goal.1) (goal.2 - spent) (goal.2 - spent)

theorem branch (ns : List Nat) (b : Bool) {spent : Nat} {goal : Int × Nat}
    (ok : joined ns s) (value : flag (last ns s) = some (boolean b))
    (yes : b = true → Rest (put true (last ns s)) (spent + duration ns) goal)
    (no : b = false → Rest (put false (last ns s)) (spent + duration ns) goal) :
    Rest s spent goal := by
  have next : Rest (put b (last ns s)) (spent + duration ns) goal := by
    cases b
    · exact no rfl
    · exact yes rfl
  rw [sameSlot value] at next
  obtain ⟨le,tail⟩ := next
  refine ⟨by omega,?_⟩
  have h := past ok tail
  rwa [show goal.2 - (spent + duration ns) + duration ns = goal.2 - spent by omega] at h

theorem endAt (ns : List Nat) (n : Nat) {spent : Nat} {goal : Int × Nat}
    (len : goal.2 = length n ns + spent)
    (proof : Checks (.normal goal.1) n n ns s) : Rest s spent goal := by
  unfold Rest
  rw [len,Nat.add_sub_cancel]
  exact ⟨Nat.le_add_left .., checked ns n n proof⟩

#print axioms past
#print axioms sameSlot
#print axioms branch
#print axioms endAt
end Theseus.Framework.Lower.Profile
