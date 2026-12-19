import Theseus.Library.Mini.RelocateEntry
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

-- The table costs one credit. Every remaining credit constructs one
-- destination, even when the copy counter is zero.
example {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {n i : Nat}
    {k : Code} {vs : Stack} {info : Info}
    (h : Ready m s q) (budget : PlanAt m q.plan b) (legal : b.Legal)
    (credits : b.allocations = (i : Int)+1) (lt : i < q.size) (gt : q.cap < n)
    (le : n ≤ limit) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+11+6*q.size ≤ 2^31) :
    ∃ mid, ∃ u : Mini.State, Ready mid s q ∧ u.size = i ∧
      u.contents = List.replicate i 0 ∧ Ready mid (Relocate.tempSite m) u ∧
      To program (.live (.invoke info reserveMoveName [0,1] :: k) (.num n :: .ptr s.loc :: vs) m)
        (.live (.propagate (Catch.object (m.blocks.size+12+6*i)) ::
          Relocate.allocAgain :: Relocate.moveCode k) vs (Relocate.error mid)) := by
  obtain ⟨mid,u,a,stop⟩ := Relocate.preallocate (i := info) (order := [0,1]) (vs := vs)
    (stack := .num n :: .ptr s.loc :: vs) linked h budget legal (by omega) gt le rfl ordinary safe room
  rcases stop with ⟨_,enough,_⟩ | ⟨_,_,len,run⟩
  · unfold Relocate.Enough at enough;omega
  have eq : u.size = i := by omega
  have size := a.size
  have f := Relocate.wrapper (n := n) h
  rw [f.size] at size
  have site : Relocate.site (Relocate.frame m s n) = Relocate.tempSite m := by
    simp only [Relocate.site,Relocate.tempSite,f.size]
  rw [show mid.blocks.size+1 = m.blocks.size+12+6*i by omega] at run
  exact ⟨mid,u,a.old,eq,by rw [a.contents,eq],site ▸ a.tmp,run⟩

-- Reaching the body of an additional iteration would require a
-- strictly larger budget than the one spent to get here.
example {b : Budget} {i : Nat} (credits : b.allocations = (i : Int)+1) :
    ¬Relocate.Enough b (i+1) := by unfold Relocate.Enough;omega
