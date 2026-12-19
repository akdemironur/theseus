import Theseus.Library.Mini.GrowPrefix
import Theseus.Library.Mini.CopyDrop

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

variable {p : Program} {m : Memory} {s : Site} {q : Mini.State} {b : Budget}
  {k : Code} {vs stack : Stack} {i : Info} {n : Nat} {last : Addr} {order : List Nat}
  (link : Header.Linked library p) (h : Ready m s q) (budget : PlanAt m q.plan b)
  (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
  (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)

include link h budget hd ordinary safe

-- Allocation refusal occurs before any element copy. A caller can
-- still use a previously borrowed element, even if last was its address.
example (zero : b.allocations = 0) (room : m.blocks.size+12 ≤ 2^31) :
    ∃ out, To p (.live (.invoke i growName order :: k) stack m)
        (.live (.propagate (Catch.object (m.blocks.size+11)) :: k) vs out) ∧
      out.scopes = m.scopes ∧ (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
      (∀ j, m.blocks.size ≤ j → j < m.blocks.size+11 → out.blocks[j]? = some none) ∧
      PlanAt out q.plan b ∧ ∀ i x, q.Borrow i x → ItemAt out q.plan x := by
  obtain ⟨sc,_,_,holes,kept,old,plan⟩ := Grow.refused_post h budget n last
  exact ⟨_,Grow.no_table link h budget zero hd ordinary safe room,sc,kept,holes,plan,
    fun _ x view => old.items x view.mem⟩

-- Nonzero allocation credit starts copying in a distinct backing table.
-- Success reaches the last-element check with the whole source prefix.
example (legal : b.Legal) (ok : b.allocations ≠ 0) (pos : 0 < n)
    (le : n ≤ limit) (space : q.size ≤ n) (room : m.blocks.size+7*q.size+14 ≤ 2^31) :
    (∃ out v, To p (.live (.invoke i growName order :: k) stack m) (.live (Grow.tail k) vs out) ∧
      Ready out s q ∧ Ready out (Grow.temp m s q n last).f.site v ∧
      v.contents = q.contents ∧ v.cap = n ∧ v.table = m.blocks.size+11) ∨
    (∃ out code, To p (.live (.invoke i growName order :: k) stack m)
      (.live (.propagate (Catch.object out.blocks.size) :: Copy.again :: Grow.tail k) vs
        (Copy.raised out code)) ∧ Ready out s q) := by
  obtain ⟨out,v,_,_,_,result⟩ :=
    Grow.copy_prefix (i := i) link h budget legal ok pos le space hd ordinary safe room
  rcases result with ⟨sz,c,run⟩|⟨_,_,code,_,_,c,run⟩
  · exact .inl ⟨out,v,run,c.frame.original,c.frame.tmp,
      by rw [c.frame.values,sz]; simp [Mini.State.size,Mini.State.contents,values,← List.map_take],c.cap,c.table.trans Grow.table_index⟩
  · exact .inr ⟨out,code,run,c.frame.original⟩
