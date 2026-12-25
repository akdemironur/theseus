import Theseus.Library.Mini.CopyFailure

/-! The iteration's local block has no pending cleanup after append.
The increment belongs only to the successful path. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m mid : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

def next (m : Memory) (j i : Nat) := put m ⟨j,0⟩ (index i) (.num (i+1 : Nat))

theorem increment (slot : Slot mid ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size))
    (name : mid.lookup "d20" = .ok (.loc ⟨j,0⟩)) (room : u.size < limit) :
    Exec p Source.copyInc mid (next mid j u.size) := by
  have fits : Fits ((u.size : Int)+1) := by unfold Fits; unfold limit at room; omega
  have one : Eval p (.lit (Source.info "70:12") 1) mid (.num 1) mid := Eval.lit
  have left : Eval p (Source.variableAt "70:7" "d20" .int) mid (.loc ⟨j,0⟩) mid := Eval.var name
  have step := eval_increase (i := Source.info "70:7" .int .lvalue) rfl one left slot fits
  rw [show (u.size : Int)+1 = ((u.size+1 : Nat) : Int) by simp] at step
  exact Exec.discard step

theorem inc (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (change : Added m.enter mid 7 (u.touches t) (Append.nextItem m x).owns)
    (ready : Ready mid t (u.push (Append.nextItem m x)))
    (paid : PlanAt mid u.plan (Append.nextBudget b)) :
    let out := next mid j u.size
    Changes mid out 0 (j = ·) ∧
    Slot out ⟨j,0⟩ (index (u.size+1)) 0 .int .live (.num (u.size+1 : Nat)) ∧
    Ready out t (u.push (Append.nextItem m x)) ∧ PlanAt out q.plan (Append.nextBudget b) ∧
    Exec p Source.copyInc mid out := by
  have lt : j < m.blocks.size := (Array.getElem?_eq_some_iff.mp f.slot.present).choose
  have slot := f.slot.transport (out := mid) (change.same _ lt f.disjoint) ready.runtime
  have effect : Changes mid (next mid j u.size) 0 (j = ·) :=
    Changes.write slot _ rfl
  have outside : ¬ (u.push (Append.nextItem m x)).touches t j := by
    rw [State.touches_push]
    exact not_or_intro f.disjoint (by simp only [Append.nextItem,Item.owns];omega)
  have name : mid.lookup "d20" = .ok (.loc ⟨j,0⟩) := by
    simp only [Memory.lookup,change.scopes,Memory.enter]
    exact f.cursor
  have bound := Nat.lt_of_lt_of_le (f.more borrow) f.tmp.layout.legal.limit
  refine ⟨effect,slot.after trivial,ready.transport ?_ ready.runtime,?_,increment slot name bound⟩
  · rintro r hit lt
    exact effect.same _ lt (by rintro rfl; exact outside hit)
  · rw [← f.shared]
    exact paid.transport (fun r hit lt => effect.same _ lt (by rintro rfl; exact f.disjoint (.inr hit)))
      ready.runtime

theorem leave (scopes : mid.scopes = m.enter.scopes) :
    To p (.live (.leave :: again :: k) vs mid)
      (.live (test ++ k) vs ⟨mid.blocks,m.scopes⟩) := by
  have empty : mid.actions = [] := by simp only [Memory.actions,scopes,Memory.enter];rfl
  have eq : mid.leave = ⟨mid.blocks,m.scopes⟩ := by simp only [Memory.leave,scopes,Memory.enter];rfl
  refine (To.leave empty).trans ?_
  rw [eq]
  exact To.step (u := .live (.exec .skip :: (test ++ k)) vs ⟨mid.blocks,m.scopes⟩)
    rfl rfl (Exec.skip _ _)

theorem extend (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) :
    (u.push (Append.nextItem m x)).contents =
      q.contents.take (u.push (Append.nextItem m x)).size := by
  rw [State.push_size,List.take_add_one,← f.values]
  have atIndex : q.contents[u.size]? = some x.value := by
    simp only [State.contents,values,List.getElem?_map,show q.items[u.size]? = some x from borrow]
    rfl
  rw [atIndex]
  simp [State.push,State.contents,values,Append.nextItem]

theorem step (link : Header.Linked library p) (f : Frame m s q t u j b)
    (borrow : q.Borrow u.size x) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (phase : Object.Ordinary k) (room : m.blocks.size + 7 ≤ 2^31) :
    ∃ out, Progress m out s q t u (u.push (Append.nextItem m x)) j (Append.nextBudget b) 1 0 ∧
      To p (.live (.exec Source.copyStep :: again :: k) vs m)
        (.live (test ++ k) vs out) := by
  obtain ⟨source,fits,apart⟩ := f.entry borrow
  have ordinary : Object.Ordinary (tail k) := fun m v => phase m v
  obtain ⟨mid,run,effect,ready,paid⟩ := Append.success (i := Source.info "69:7" .void)
    (order := [0,1]) (stack := .loc x.loc :: .ptr t.loc :: vs) (vs := vs)
    link f.tmp.enter f.entered source apart rfl ordinary f.legal ok available (f.more borrow) fits room
  have full := call f borrow (by intro eq; cases eq) run
  obtain ⟨bump,slot,after,afterPlan,add⟩ := inc (p := p) f borrow effect ready paid
  let nextMem := next mid j u.size
  let out : Memory := ⟨nextMem.blocks,m.scopes⟩
  have diff : Added m.enter nextMem 7 (writes t u j) (Append.nextItem m x).owns :=
    (effect.widen (V := writes t u j) (fun _ => Or.inl)).after bump (fun _ => Or.inr)
  have delta : Added m out 7 (writes t u j) (inside (u.push (Append.nextItem m x)).items) := by
    refine ⟨rfl,diff.size,diff.dead,diff.same,?_⟩
    intro r lo hi free
    exact diff.holes r lo hi (fun own => free (State.inside_push.mpr (.inr own)))
  refine ⟨out,?_,full.trans ?_⟩
  · refine f.advance delta ?_ (State.push_size _ _) rfl rfl ?_
      (after.leaveBlock f.original.runtime) (afterPlan.leaveBlock f.original.runtime)
      ((f.legal.spend _).spend _) f.shared ?_ (extend f borrow) ?_
    · simp [State.push,State.size]
    · intro r hit
      rcases State.inside_push.mp hit with old|new
      · exact .inl old
      · simp only [Append.nextItem,Item.owns] at new
        exact .inr (by omega)
    · rw [State.push_size]
      exact borrow.within
    · rw [State.push_size]
      exact slot.transport rfl f.original.runtime
  exact To.step (u := .live (.exec Source.copyInc :: .leave :: again :: k) vs mid)
    rfl rfl ((add _ _).trans (leave diff.scopes))

end Theseus.Library.Mini.Copy
