import Theseus.StateMatch

/-! Breadth-first exploration optionally coalesces identical pending jobs.
A job remains indexed by remaining fuel. Jobs at different depths do not
subsume one another. A failed comparison retains both jobs. -/
namespace Theseus
namespace Coalesce

private abbrev Jobs := List (State × Nat)

private def enqueue (s : State) (d : Nat) (todo : Jobs) : Jobs :=
  if todo.any (fun j => j.2 == d && (StateMatch.check s j.1).isSome) then todo
  else todo ++ [(s,d)]

private def add (xs : List State) (d : Nat) (todo : Jobs) : Jobs :=
  xs.foldl (fun q s => enqueue s d q) todo

private theorem mem_enqueue {j : State × Nat} :
    j ∈ enqueue s d todo ↔ j = (s,d) ∨ j ∈ todo := by
  unfold enqueue
  split
  · rename_i h
    obtain ⟨⟨u,e⟩,member,found⟩ := List.any_eq_true.mp h
    obtain ⟨hd,eq⟩ := Bool.and_eq_true_iff.mp found
    have id : (s,d) = (u,e) := Prod.ext (StateMatch.sound eq) (eq_of_beq hd).symm
    exact ⟨Or.inr,fun x => x.elim (fun hit => (hit.trans id).symm ▸ member) (fun y => y)⟩
  · simp [or_comm]

private theorem mem_add {j : State × Nat} :
    j ∈ add xs d todo ↔ (∃ u ∈ xs, j = (u,d)) ∨ j ∈ todo := by
  induction xs generalizing todo with
  | nil => simp [add]
  | cons x xs ih =>
    change j ∈ add xs d (enqueue x d todo) ↔ _
    rw [ih,mem_enqueue]
    simp [or_assoc,or_comm]

private def bfs (p : Program) (arity : Nat) : Nat → Jobs → Exploration → Exploration
  | _, [], r => r
  | 0, _ :: _, r => {r with nodeCut := true}
  | n + 1, (.final o, _) :: todo, r =>
    bfs p arity n todo {r with outcomes := o :: r.outcomes}
  | n + 1, (.live .., 0) :: todo, r =>
    bfs p arity n todo {r with depthCut := true}
  | n + 1, (s@(.live ..), d + 1) :: todo, r =>
    let children := successors p arity s
    bfs p arity n (add children.1 d todo)
      {r with choiceCut := r.choiceCut || !children.2}

private def Pending (p : Program) (o : Outcome) (todo : Jobs) : Prop :=
  ∃ j ∈ todo, Reaches p .all j.1 (.final o)

private theorem pending_cons :
    Pending p o ((s,d) :: todo) ↔ Reaches p .all s (.final o) ∨ Pending p o todo := by
  simp [Pending]

private theorem pending_add :
    Pending p o (add xs d todo) ↔
      (∃ t ∈ xs, Reaches p .all t (.final o)) ∨ Pending p o todo := by
  refine ⟨?_,?_⟩
  · rintro ⟨j,h,path⟩
    rcases mem_add.mp h with ⟨t,hit,rfl⟩ | old
    · exact .inl ⟨t,hit,path⟩
    · exact .inr ⟨j,old,path⟩
  · rintro (⟨t,hit,path⟩ | ⟨j,old,path⟩)
    · exact ⟨(t,d),mem_add.mpr (.inl ⟨t,hit,rfl⟩),path⟩
    · exact ⟨j,mem_add.mpr (.inr old),path⟩

private theorem final_reaches : Reaches p .all (.final a) (.final b) ↔ b = a := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | cons step _ => cases step
  · rintro rfl
    exact .refl

/-- Soundness holds even when the search stops early. Completeness requires
the absence of every cutoff, including the successor arity limit. -/
private theorem invariant (p : Program) (arity n : Nat) (todo : Jobs) (r : Exploration)
    (o : Outcome) :
    let result := bfs p arity n todo r
    let possible := o ∈ r.outcomes ∨ Pending p o todo
    (o ∈ result.outcomes → possible) ∧
      (result.complete → r.complete ∧ (possible → o ∈ result.outcomes)) := by
  induction n generalizing todo r with
  | zero => cases todo <;> simp [bfs,Exploration.complete,Pending]; exact Or.inl
  | succ n ih =>
    rcases todo with _ | ⟨⟨s, d⟩, todo⟩
    · simp [bfs,Pending]
    dsimp only
    rw [pending_cons]
    cases s with
    | final a =>
      rw [bfs]
      simpa only [Exploration.complete,final_reaches,List.mem_cons,or_assoc,or_left_comm,or_comm]
        using ih todo {r with outcomes := a :: r.outcomes}
    | live k vs m =>
      cases d with
      | zero =>
        rw [bfs]
        obtain ⟨sound,complete⟩ := ih todo {r with depthCut := true}
        refine ⟨fun h => (sound h).imp_right Or.inr,fun hc => ?_⟩
        have prev := (complete hc).1
        simp [Exploration.complete] at prev
      | succ d =>
        rw [bfs]
        let s := State.live k vs m
        let next := successors p arity s
        obtain ⟨sound,complete⟩ := ih (add next.1 d todo)
          {r with choiceCut := r.choiceCut || !next.2}
        rw [pending_add] at sound complete
        constructor
        · intro h
          rcases sound h with old | ⟨t,ht,reach⟩ | rest
          · exact .inl old
          · exact .inr (.inl (.cons (successors_sound p arity _ _ ht) reach))
          · exact .inr (.inr rest)
        · intro hc
          obtain ⟨prev,done⟩ := complete hc
          have ok : r.complete = true ∧ next.2 = true := by
            simpa [Exploration.complete,and_assoc] using prev
          refine ⟨ok.1,fun h => done ?_⟩
          rcases h with old | path | rest
          · exact .inl old
          · cases path with
            | cons hs hr => exact .inr (.inl ⟨_,successors_complete p arity _ _ ok.2 hs,hr⟩)
          · exact .inr (.inr rest)

end Coalesce
open Coalesce

def coalesce (p : Program) (nodes fuel arity : Nat) : Exploration :=
  let r := bfs p arity nodes [(initial p,fuel)] {}
  {r with outcomes := r.outcomes.reverse}

theorem coalesce_sound (h : o ∈ (coalesce p nodes fuel arity).outcomes) : OutcomeOf p o := by
  refine ⟨.final o,?_,.done⟩
  simp only [coalesce,List.mem_reverse] at h
  simpa [Pending] using (invariant p arity nodes [(initial p,fuel)] {} o).1 h

theorem coalesce_complete (hc : (coalesce p nodes fuel arity).complete) (h : OutcomeOf p o) :
    o ∈ (coalesce p nodes fuel arity).outcomes := by
  obtain ⟨t,hr,hf⟩ := h
  cases hf
  simp only [coalesce,List.mem_reverse]
  exact ((invariant p arity nodes [(initial p,fuel)] {} o).2 hc).2
    (.inr (pending_cons.mpr (.inl hr)))

theorem coalesce_iff (hc : (coalesce p nodes fuel arity).complete) :
    o ∈ (coalesce p nodes fuel arity).outcomes ↔ OutcomeOf p o :=
  ⟨coalesce_sound,coalesce_complete hc⟩

theorem coalesce_matches (hc : (coalesce p n f a).complete) (hd : (explore p n' f' a').complete) :
    o ∈ (coalesce p n f a).outcomes ↔ o ∈ (explore p n' f' a').outcomes :=
  (coalesce_iff hc).trans (explore_iff hd).symm

end Theseus
