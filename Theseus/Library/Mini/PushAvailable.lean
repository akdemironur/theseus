import Theseus.Library.Mini.PushFast

/-! Reuse append's linked implementation under the checked reference
and expose its three credit-dependent exits to the outer caller. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack} {γ : GName}

theorem available (link : Header.Linked library p) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (input : Append.Input Tracked.Members m s q x)
    (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs)) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false) (room : m.blocks.size+9 ≤ 2^31)
    (space : q.size < q.cap) :
    Rule γ p (.live (.invoke i pushName order :: k) stack m) m (usingPlan concrete concretePlan γ s q b)
      k vs (inCapacity concrete concretePlan γ m s q x b) := by
  obtain ⟨borrow,fits,apart⟩ := Append.read_source h input
  have current : Ready (branch m s x) s q := h.body.enter
  have budget : PlanAt (branch m s x) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) current.runtime
  have src : Tracked.Members (branch m s x) q.plan x :=
    borrow.transport (fun _ _ lt => Method.prior lt) current.runtime
  have phase : Object.Ordinary (fast k) := fun u v => ordinary u v
  have gatherArgs : gather [0,1] (.loc x.loc :: .ptr s.loc :: vs) =
      ([.ptr s.loc,.loc x.loc],vs) := rfl
  have sz : (branch m s x).blocks.size = m.blocks.size+1 := size (x := x)
  have reject {c : Budget} {d : Nat} {code : Int}
      (failure : Append.unwind p (invoke m s x k vs) (branch m s x) s q c d code (fast k) vs) :
      Rule γ p (.live (.invoke i pushName order :: k) stack m) m (usingPlan concrete concretePlan γ s q b)
        k vs (rejected concrete concretePlan γ m s q c (d+1) code) := by
    obtain ⟨out,run,effect⟩ := failure
    exact abort (x := x) h plan ⟨out,append_call link h borrow hd ordinary (by omega) space
      (by intro eq; cases eq) run,effect⟩
  unfold inCapacity
  split
  · rename_i zero
    exact reject (d := 2) (Append.denied link current budget src gatherArgs phase zero
      (by omega) (safe _))
  rename_i ok
  split
  · rename_i zero
    exact reject (d := 7) (Append.failed link current budget src apart gatherArgs phase legal ok zero
      (by omega) (safe _))
  rename_i yes
  obtain ⟨out,run,step,after,charged⟩ := Append.success (i := Source.info "111:7" .void) link
    current budget src apart gatherArgs phase legal ok yes space fits (by omega)
  have new : Append.nextItem (branch m s x) x = newItem m x := by
    simp only [Append.nextItem,newItem,sz,Nat.add_assoc]
  rw [new] at step after
  have path := append_call (i := i) link h borrow hd ordinary (by omega) space
    (by intro eq; cases eq) run
  obtain ⟨final,done,effect,ready,paid⟩ := returned h path step after charged
  have origin (j) (hit : (q.push (newItem m x)).touches s j) :
      q.touches s j ∨ m.blocks.size ≤ j := by
    rcases State.touches_push.mp hit with old|fresh
    · exact .inl old
    simp only [newItem,Item.owns] at fresh
    exact .inr (by omega)
  refine Rule.lift (out := final) (exit := .value .unit) (word := []) done ?_
  dsimp only [appended]
  iintro H
  imod usingPlan.exchange h plan ready paid origin effect.same $$ H with ⟨W,V⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,effect,ready.layout,paid.layout⟩

end Theseus.Library.Mini.Push
