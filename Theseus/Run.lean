import Theseus.Machine

namespace Theseus

def run (p : Program) : Nat → State → Option Outcome
  | _, .final o => some o
  | 0, .live .. => none
  | fuel + 1, s => (step p s).bind fun (_, t) => run p fuel t

/-- An argument load reads the object exactly when this stage runs.
    The next stage receives the captured value, even if it will invoke a
    sibling which changes the operand's storage. -/
theorem capture_load {m : Memory} (read : m.load v = .ok value)
    (i : Info) (tree : CallTree) (slot : Nat) (todo : List CallStage) (saved : CallResults)
    (k : Code) (vs : Stack) :
    Steps p mode 2
      (.live (.cast i "LValueToRValue" :: .saveCall tree slot todo saved :: k) (v :: vs) m)
      (nextStage tree ((slot, value) :: saved) k vs m todo) := by
  refine .cons .convert ?_
  have converted : applyCast i "LValueToRValue" (.saveCall tree slot todo saved :: k)
      (v :: vs) m = .live (.saveCall tree slot todo saved :: k) (value :: vs) m := by
    simp [applyCast, checked, pop, castValue, read, Bind.bind, Except.bind]
    rfl
  rw [converted]
  exact .cons (.saveCall (.result (callPlan_iff.mpr rfl))) .refl

theorem run_sound (h : run p fuel s = some o) :
    ∃ t, Reaches p mode s t ∧ Final t o := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | final => cases h; exact ⟨_, .refl, .done⟩
    | live => contradiction
  | succ n ih =>
    cases s with
    | final => cases h; exact ⟨_, .refl, .done⟩
    | live code vs m =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨⟨l, t⟩, hs, ht⟩ := h
      obtain ⟨u, hr, hf⟩ := ih ht
      exact ⟨u, .cons (step_sound hs) hr, hf⟩

theorem run_complete (h : Reaches p .fixed s t) (hf : Final t o) :
    ∃ n, ∀ k, n ≤ k → run p k s = some o := by
  induction h with
  | refl => cases hf; exact ⟨0, fun k _ => by cases k <;> rfl⟩
  | @cons s t u hs _ ih =>
    obtain ⟨l, hl⟩ := step_complete hs
    obtain ⟨n, hn⟩ := ih hf
    refine ⟨n + 1, ?_⟩
    intro k hk
    cases k with
    | zero => contradiction
    | succ k =>
      cases s with
      | final => contradiction
      | live => simp only [run, hl, Option.bind_some]; exact hn k (Nat.le_of_succ_le_succ hk)

theorem initial_sound (h : run p fuel (initial p) = some o) : OutcomeOf p o :=
  run_sound h

theorem fixed_deterministic (ha : Step p .fixed s a) (hb : Step p .fixed s b) : a = b := by
  obtain ⟨_, ha⟩ := step_complete ha
  obtain ⟨_, hb⟩ := step_complete hb
  exact congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))

/-- Every nonfinal state has exactly one executable transition. -/
theorem progress (p : Program) (s : State) :
    (∃ o, Final s o) ∨ ∃ l t, step p s = some (l, t) := by
  cases s with
  | final o => exact .inl ⟨o, .done⟩
  | live k vs m =>
    cases k with
    | nil => exact .inr ⟨_, _, rfl⟩
    | cons c rest => exact .inr ⟨(dispatch p c rest vs m).1, (dispatch p c rest vs m).2, rfl⟩

theorem final_no_step (hf : Final s o) (h : Step p mode s t) : False := by
  cases hf
  cases h

theorem Reaches.trans (a : Reaches p mode s t) (b : Reaches p mode t u) :
    Reaches p mode s u := by
  induction a with
  | refl => exact b
  | cons h _ ih => exact .cons h (ih b)

/-- State the assumption solely in terms of the unrestricted relation. -/
def Deterministic (p : Program) : Prop :=
  ∀ ⦃s t u⦄, Reaches p .all (initial p) s → Step p .all s t → Step p .all s u → t = u

theorem reachable_complete (hd : Deterministic p) (hr : Reaches p .all (initial p) s)
    (hs : Step p .all s t) : ∃ label, step p s = some (label, t) := by
  rcases progress p s with ⟨o, hf⟩ | ⟨l, u, hu⟩
  · exact (final_no_step hf hs).elim
  · have eq := hd hr hs (step_sound hu)
    exact ⟨l, eq.symm ▸ hu⟩

theorem deterministic_complete (hd : Deterministic p) (h : OutcomeOf p o) :
    ∃ n, ∀ fuel, n ≤ fuel → run p fuel (initial p) = some o := by
  obtain ⟨t, ht, hf⟩ := h
  suffices lift : ∀ {s u}, Reaches p .all s u → Reaches p .all (initial p) s →
      Reaches p .fixed s u from run_complete (lift ht .refl) hf
  intro s u h
  induction h with
  | refl => exact fun _ => .refl
  | cons hs _ ih =>
    intro hr
    obtain ⟨_, hstep⟩ := reachable_complete hd hr hs
    exact .cons (step_sound hstep) (ih (hr.trans (.cons hs .refl)))

/-- Exhaustion leaves a reachable, unfinished state. It does not prove divergence. -/
theorem exhausted (h : run p fuel s = none) :
    ∃ k vs m, Steps p .fixed fuel s (.live k vs m) := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | final => contradiction
    | live => exact ⟨_, _, _, .refl⟩
  | succ n ih =>
    cases s with
    | final => contradiction
    | live k vs m =>
      rcases progress p (.live k vs m) with ⟨_, hf⟩ | ⟨l, t, hs⟩
      · cases hf
      · simp only [run, hs, Option.bind_some] at h
        obtain ⟨k', vs', m', hr⟩ := ih h
        exact ⟨k', vs', m', .cons (step_sound hs) hr⟩

/-- Even if orders produce different intermediate states, accessibility in
    the full relation suffices for termination of the selected order. -/
theorem terminates (h : Acc (fun t s => Step p .all s t) s) :
    ∃ t o, Reaches p .fixed s t ∧ Final t o := by
  induction h with
  | intro s _ ih =>
    rcases progress p s with ⟨o, hf⟩ | ⟨l, t, hs⟩
    · exact ⟨s, o, .refl, hf⟩
    · obtain ⟨u, o, hr, hf⟩ := ih t (step_sound hs)
      exact ⟨u, o, .cons (step_sound hs) hr, hf⟩

theorem unique_complete (h : Acc (fun t s => Step p .all s t) (initial p))
    (unique : ∀ o', OutcomeOf p o' → o' = o) :
    ∃ n, ∀ fuel, n ≤ fuel → run p fuel (initial p) = some o := by
  obtain ⟨_, out, hr, hf⟩ := terminates h
  obtain ⟨n, hn⟩ := run_complete hr hf
  have eq := unique out (initial_sound (hn n (Nat.le_refl _)))
  exact ⟨n, eq ▸ hn⟩

end Theseus
