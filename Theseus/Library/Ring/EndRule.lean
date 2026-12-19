import Theseus.Library.Ring.API
import Theseus.Library.Ring.EndCall
import Theseus.Library.Ring.Destruction

/-! A returned reference points to the element at the indicated logical
offset. Exactly one integer ticket is temporarily removed from the view.
All calls share one implementation link and the same representation. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program}

theorem end_spec (link : Header.Linked library p) (side : End) : BorrowEnd p concrete side := by
  intro s n xs x γ m k vs live access phase space i order stack hd
  change Live s n m at live
  refine expose_single (xs := xs) live ?_
  intro q b c u rep r
  let j := side.index q.count
  have found : xs[j]? = some x := by simpa only [j,rep.count] using access
  have valid := (List.getElem?_eq_some_iff.mp found).choose
  have positive : 0 < q.count := by rw [rep.count]; omega
  have path := side.invoke (i := i) link r.read (rep.capacity.symm ▸ rep.head)
    (by rw [rep.count,rep.capacity]; exact rep.bound) positive (rep.capacity.symm ▸ live.capacity.2)
    hd phase space
  have change : Changes m (Method.padded m side.cost) side.cost (fun _ => False) :=
    Changes.holes _ _ _
  refine Rule.lift (exit := .value (.loc (side.reference s q))) (out := Method.padded m side.cost)
    path ?_
  iintro ⟨H,B⟩
  imodintro
  isplitl [H]
  · iapply heap_padded r.layout.receiver.runtime side.cost $$ H
  iexists side.reference s q
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,live.stable change,change,slot q.capacity q.head j,
      by rw [rep.capacity]; exact slot_bound rep.positive _ _,rfl⟩
  unfold End.reference
  unfold j at found
  iapply lend rep found $$ B

theorem api (link : Header.Linked library p) :
    API p concrete attached iterator IteratorResult.lifetime :=
  ⟨spec link,IteratorResult.iterators link,end_spec link⟩

end Theseus.Library.Ring
