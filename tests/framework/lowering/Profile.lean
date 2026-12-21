import tests.framework.lowering.Reflect

/-! Source-side proof of the comparison restriction and exact path costs.
The proof checks a whole interval between choices, with a common endpoint
when possible. Distinct final costs are allowed at the last choice. -/
namespace Theseus.Framework.Lower

structure Profile (s : Config) (out : Outcome) (a b : Nat) : Prop where
  orders : ScalarOrders s
  bound : ∀ {n t}, Prefix n s t → n ≤ max a b
  finals : ∀ {n o}, Prefix n s (.final o) ↔ o = out ∧ (n = a ∨ n = b)

namespace Profile
variable {s t : Config} {out : Outcome} {a b i j k l n : Nat} {pc : Pending}
  {vs : Stack} {m : Memory}

theorem terminal (x : Outcome) : Profile (.final x) x 0 0 := by
  constructor
  · intro n t h
    cases h with
    | refl => rfl
    | cons step => cases step
  · intro n t h
    cases h with
    | refl => exact Nat.zero_le _
    | cons step => cases step
  · intro n o
    constructor
    · intro h
      cases h with
      | refl => exact ⟨rfl,.inl rfl⟩
      | cons step => cases step
    · rintro ⟨rfl,rfl|rfl⟩ <;> exact .refl

theorem fork (ok : PlainCmp (.live pc vs m))
    (left : Profile (next .left pc vs m) out i j)
    (right : Profile (next .right pc vs m) out k l)
    (merge : ∀ z, ((z = i ∨ z = j) ∨ (z = k ∨ z = l)) ↔ z = a ∨ z = b) :
    Profile (.live pc vs m) out (a+1) (b+1) := by
  constructor
  · intro n t h
    cases h with
    | refl => exact ok
    | cons step tail =>
      cases step with
      | take ord =>
        cases ord
        · exact left.orders tail
        · exact right.orders tail
  · intro n t h
    cases h with
    | refl => exact Nat.zero_le _
    | cons step tail =>
      have := (merge i).mp (.inl (.inl rfl))
      have := (merge j).mp (.inl (.inr rfl))
      have := (merge k).mp (.inr (.inl rfl))
      have := (merge l).mp (.inr (.inr rfl))
      cases step with
      | take ord =>
        cases ord
        · have := left.bound tail; omega
        · have := right.bound tail; omega
  · intro n o
    constructor
    · intro h
      cases h with
      | cons step tail =>
        cases step with
        | take ord =>
          cases ord
          · obtain ⟨eq,cost⟩ := left.finals.mp tail
            exact ⟨eq,by have := (merge _).mp (.inl cost); omega⟩
          · obtain ⟨eq,cost⟩ := right.finals.mp tail
            exact ⟨eq,by have := (merge _).mp (.inr cost); omega⟩
    · rintro ⟨rfl,h⟩
      cases n with
      | zero => omega
      | succ n =>
        rcases (merge n).mpr (by omega) with first | second
        · exact .cons (.take .left) (left.finals.mpr ⟨rfl,first⟩)
        · exact .cons (.take .right) (right.finals.mpr ⟨rfl,second⟩)

def fixed : Pending → Bool
  | .compare _ :: _ => false
  | _ => true

theorem same (h : fixed pc = true) : next .left pc vs m = next .right pc vs m := by
  cases pc with
  | nil => rfl
  | cons c tail =>
    cases c <;> try rfl
    case perform a => cases a <;> rfl
    case compare => contradiction
    case val v => cases v <;> rfl
    case place p => cases p <;> rfl

def line : Nat → Config → Option Config
  | 0, s => some s
  | n+1, s@(.live pc vs m) =>
    if plain s && fixed pc then line n (next .left pc vs m) else none
  | _+1, .final _ => none

theorem back (eq : line n s = some t) (rest : Profile t out a b) :
    Profile s out (a+n) (b+n) := by
  induction n generalizing s with
  | zero => cases Option.some.inj eq; exact rest
  | succ n ih =>
    cases s with
    | final => contradiction
    | live pc vs m =>
      rw [line] at eq
      split at eq
      · rename_i both
        obtain ⟨ok,one⟩ := Bool.and_eq_true_iff.mp both
        have left := ih eq
        exact fork ok left (same one ▸ left) (fun _ => or_self_iff)
      · contradiction

def edge (ord : Order) (n : Nat) : Config → Option Config
  | s@(.live pc vs m) => if plain s then line n (next ord pc vs m) else none
  | .final _ => none

def cut (n : Nat) (s : Config) := (edge .left n s).getD s

theorem join (n a b : Nat)
    (left : edge .left n s = some (cut n s))
    (right : edge .right n s = some (cut n s))
    (tail : Profile (cut n s) out a b) :
    Profile s out (a+n+1) (b+n+1) := by
  cases s with
  | final => contradiction
  | live pc vs m =>
    rw [edge] at left right
    split at left
    · rename_i ok
      rw [ite_eq_left ok] at right
      exact fork ok (back left tail) (back right tail) (fun _ => or_self_iff)
    · contradiction

theorem finish (i j : Nat)
    (left : edge .left i s = some (.final out))
    (right : edge .right j s = some (.final out)) :
    Profile s out (i+1) (j+1) := by
  cases s with
  | final => contradiction
  | live pc vs m =>
    rw [edge] at left right
    split at left
    · rename_i ok
      rw [ite_eq_left ok] at right
      have x := back left (terminal out)
      have y := back right (terminal out)
      exact fork ok x y (by intro z; simp)
    · contradiction

/-- Each number in the list counts fixed steps after a scheduling
point. The last two numbers may differ if one order faults earlier.
The checker never compares functions, expressions or sparse maps by
an approximate equality. Both endpoints must be the same Lean term
up to definitional equality. -/
def Checks (out : Outcome) (i j : Nat) : List Nat → Config → Prop
  | [], s => edge .left i s = some (.final out) ∧ edge .right j s = some (.final out)
  | n :: ns, s =>
    edge .left n s = some (cut n s) ∧ edge .right n s = some (cut n s) ∧
      Checks out i j ns (cut n s)

def length (last : Nat) : List Nat → Nat
  | [] => last+1
  | n :: ns => length last ns + n + 1

theorem checked (ns : List Nat) (i j : Nat) (proof : Checks out i j ns s) :
    Profile s out (length i ns) (length j ns) := by
  induction ns generalizing s with
  | nil =>
    rw [Checks] at proof
    exact finish i j proof.1 proof.2
  | cons n ns ih =>
    rw [Checks] at proof
    exact join n _ _ proof.1 proof.2.1 (ih proof.2.2)

end Profile
end Theseus.Framework.Lower
