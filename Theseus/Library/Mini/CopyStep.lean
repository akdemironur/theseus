import Theseus.Library.Mini.CopyIncrement

namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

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
