import Theseus.Behavior
import Theseus.Run

/-! Inspect a complete call before the machine consumes its return value.
A single permitted execution can refute an all-orders claim. A fault or
an exhausted budget supplies no evidence of a returned value or store. -/
namespace Theseus.Framework.Counterexample

def check (p : Program) (s : State) (fuel : Nat) (inspect : Stack → Memory → Bool) : Bool :=
  match s, fuel with
  | .live [] vs m, _ => inspect vs m
  | .live (_::_) .., n+1 =>
    match step p s with
    | some (_, next) => check p next n inspect
    | none => false
  | _, _ => false

variable {p : Program} {s : State} {vs vs' : Stack} {out out' : Memory}

/-- Use `decide +kernel` on the concrete check. The trace mentions
neither the interpreter nor its budget. -/
theorem witness {inspect : Stack → Memory → Bool}
    (fuel : Nat) (h : check p s fuel inspect = true) :
    ∃ vs out, Reaches p .all s (.live [] vs out) ∧ inspect vs out = true := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | final => contradiction
    | live code stack m =>
      cases code with
      | nil => exact ⟨_,_,.refl,h⟩
      | cons => contradiction
  | succ n ih =>
    cases s with
    | final => contradiction
    | live code stack m =>
      cases code with
      | nil => exact ⟨_,_,.refl,h⟩
      | cons =>
        rw [check] at h
        split at h
        · rename_i _ _ eq
          obtain ⟨_,_,trace,ok⟩ := ih h
          exact ⟨_,_,.cons (step_sound eq) trace,ok⟩
        · contradiction

private theorem finished (stack : Stack) : ∃ o, finish stack = .final o := by
  unfold finish
  split <;> exact ⟨_, rfl⟩

private theorem extend (path : Reaches p .all s (.live [] vs out)) :
    ∃ ρ, Behavior.Run p s ρ ∧ ∀ i, Reaches p .all (ρ i) (.live [] vs out) ∨ ρ i = finish vs := by
  generalize eq : State.live [] vs out = t at path
  induction path with
  | refl =>
    subst_vars
    let trace : Nat → State := fun i => Nat.casesOn i (.live [] vs out) (fun _ => finish vs)
    refine ⟨trace, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact .inl .finish
      | succ =>
        refine .inr ⟨?_,rfl⟩
        change ¬ ∃ u, Step p .all (finish vs) u
        obtain ⟨_,e⟩ := finished vs
        rw [e]
        exact fun ⟨_,h⟩ => final_no_step .done h
    · intro i
      cases i
      · exact .inl .refl
      · exact .inr rfl
  | @cons x y z step path ih =>
    obtain ⟨ρ, run, suffix⟩ := ih eq
    let trace : Nat → State := fun i => Nat.casesOn i x ρ
    refine ⟨trace, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact .inl (show Step p .all x (ρ 0) from run.1.symm ▸ step)
      | succ n => exact run.2 n
    · intro i
      cases i with
      | zero => subst z; exact .inl (.cons step path)
      | succ n => exact suffix n

/-- The only successor of an empty continuation is final. Consequently a
universal promise at that cut must describe the observed stack and store. -/
theorem agrees {allow : State → State → Prop}
    (path : Reaches p .all s (.live [] vs out))
    (promise : Behavior.MustReach p s (.live [] vs' out') allow) :
    vs = vs' ∧ out = out' := by
  obtain ⟨ρ, run, suffix⟩ := extend path
  obtain ⟨n, hit, _⟩ := promise.2 ρ run
  have remaining := suffix n
  rw [hit] at remaining
  rcases remaining with steps | eq
  · cases steps with
    | refl => exact ⟨rfl,rfl⟩
    | cons step tail =>
      cases step
      obtain ⟨_,e⟩ := finished vs'
      rw [e] at tail
      cases tail with | cons h _ => cases h
  · obtain ⟨_,e⟩ := finished vs
    rw [e] at eq
    contradiction

end Theseus.Framework.Counterexample
