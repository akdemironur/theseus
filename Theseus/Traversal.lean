import Theseus.Run

namespace Theseus

/-- A cutoff records a limit on the search. Another branch may already
    have reached every outcome of the unfinished branch. -/
structure Exploration where
  outcomes : List Outcome := []
  depthCut : Bool := false
  nodeCut : Bool := false
  choiceCut : Bool := false
  deriving Repr, Inhabited

def Exploration.complete (r : Exploration) : Bool :=
  !(r.depthCut || r.nodeCut || r.choiceCut)

private abbrev Jobs := List (State × Nat)

/-- Each pop spends one node. Only following a transition spends depth,
    so a final state at depth zero still contributes an observation.
    Siblings retain their own fuel and the first successor is visited first. -/
private def dfs (next : State → List State × Bool) : Nat → Jobs → Exploration → Exploration
  | _, [], r => r
  | 0, _ :: _, r => {r with nodeCut := true}
  | n + 1, (.final o, _) :: todo, r =>
    dfs next n todo {r with outcomes := o :: r.outcomes}
  | n + 1, (.live .., 0) :: todo, r =>
    dfs next n todo {r with depthCut := true}
  | n + 1, (s@(.live ..), d + 1) :: todo, r =>
    let children := next s
    dfs next n (children.1.map (·, d) ++ todo)
      {r with choiceCut := r.choiceCut || !children.2}

/-- Explore up to `nodes` states with at most `fuel` transitions per path.
    The successor provider returns a list and a flag certifying coverage of
    the current expansion. Outcome order is depth first and may repeat. -/
def traverse (next : State → List State × Bool) (nodes fuel : Nat) (s : State) : Exploration :=
  let r := dfs next nodes [(s, fuel)] {}
  {r with outcomes := r.outcomes.reverse}

variable {p : Program} {next : State → List State × Bool}

/-- The unexplored work can still account for this final observation. -/
private def Pending (p : Program) (o : Outcome) (todo : Jobs) : Prop :=
  ∃ job ∈ todo, Reaches p .all job.1 (.final o)

private theorem pending_cons :
    Pending p o ((s, d) :: todo) ↔ Reaches p .all s (.final o) ∨ Pending p o todo := by
  simp [Pending]

private theorem pending_children (xs : List State) :
    Pending p o (xs.map (·, d) ++ todo) ↔
      (∃ t ∈ xs, Reaches p .all t (.final o)) ∨ Pending p o todo := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [pending_cons, ih, or_assoc]

private theorem final_reaches : Reaches p .all (.final a) (.final b) ↔ b = a := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | cons hs _ => cases hs
  · rintro rfl
    exact .refl

private theorem dfs_sound
    (valid : ∀ s t, t ∈ (next s).1 → Step p .all s t)
    (h : o ∈ (dfs next n todo r).outcomes) :
    o ∈ r.outcomes ∨ Pending p o todo := by
  induction n generalizing todo r with
  | zero => cases todo <;> exact .inl h
  | succ n ih =>
    rcases todo with _ | ⟨⟨s, d⟩, todo⟩
    · exact .inl h
    rw [pending_cons]
    cases s with
    | final a =>
      rw [dfs] at h
      simpa only [final_reaches, List.mem_cons, or_assoc, or_left_comm] using ih h
    | live k vs m =>
      cases d with
      | zero =>
        rw [dfs] at h
        exact (ih h).imp_right Or.inr
      | succ d =>
        rw [dfs] at h
        rcases ih h with old | pending
        · exact .inl old
        right
        rcases (pending_children _).mp pending with ⟨t, ht, hr⟩ | rest
        · exact .inl (.cons (valid _ t ht) hr)
        · exact .inr rest

/-- No cutoff in the result implies no earlier cutoff. All final outcomes
    from the previous observations or the pending work then appear. -/
private theorem dfs_complete
    (covers : ∀ s t, (next s).2 = true → Step p .all s t → t ∈ (next s).1)
    (hc : (dfs next n todo r).complete = true) :
    r.complete = true ∧
      (o ∈ r.outcomes ∨ Pending p o todo → o ∈ (dfs next n todo r).outcomes) := by
  induction n generalizing todo r with
  | zero =>
    cases todo with
    | nil => exact ⟨hc, by simp [Pending, dfs]⟩
    | cons => simp [dfs, Exploration.complete] at hc
  | succ n ih =>
    rcases todo with _ | ⟨⟨s, d⟩, todo⟩
    · exact ⟨hc, by simp [Pending, dfs]⟩
    rw [pending_cons]
    cases s with
    | final a =>
      rw [dfs] at hc ⊢
      obtain ⟨prev, done⟩ := ih hc
      refine ⟨prev, ?_⟩
      simpa only [final_reaches, List.mem_cons, or_assoc, or_left_comm] using done
    | live k vs m =>
      cases d with
      | zero =>
        rw [dfs] at hc
        have prev := (ih hc).1
        simp [Exploration.complete] at prev
      | succ d =>
        rw [dfs] at hc ⊢
        obtain ⟨prev, done⟩ := ih hc
        have ok : r.complete = true ∧ (next (.live k vs m)).2 = true := by
          simpa [Exploration.complete, and_assoc] using prev
        refine ⟨ok.1, fun h => done ?_⟩
        rw [pending_children]
        rcases h with old | path | rest
        · exact .inl old
        · cases path with
          | cons hs hr => exact .inr (.inl ⟨_, covers _ _ ok.2 hs, hr⟩)
        · exact .inr (.inr rest)

theorem traverse_sound
    (valid : ∀ s t, t ∈ (next s).1 → Step p .all s t)
    (h : o ∈ (traverse next nodes fuel s).outcomes) :
    ∃ t, Reaches p .all s t ∧ Final t o := by
  refine ⟨.final o, ?_, .done⟩
  simp only [traverse, List.mem_reverse] at h
  simpa [Pending] using dfs_sound valid h

theorem traverse_complete
    (covers : ∀ s t, (next s).2 = true → Step p .all s t → t ∈ (next s).1)
    (hc : (traverse next nodes fuel s).complete = true)
    (hr : Reaches p .all s t) (hf : Final t o) :
    o ∈ (traverse next nodes fuel s).outcomes := by
  cases hf
  simp only [traverse, List.mem_reverse]
  exact (dfs_complete (o := o) covers (n := nodes) (todo := [(s, fuel)]) (r := {}) hc).2
    (.inr (pending_cons.mpr (.inl hr)))

end Theseus
