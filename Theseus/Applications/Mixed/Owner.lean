import Theseus.Framework.Automatic.Union
import Theseus.Library.Unique.Spec

/-! Place a handle, its possibly nonadjacent member and its optional
dynamic allocation in a single table item. Only the public contract is
needed, including the fate of each block after destruction. -/
noncomputable section
namespace Theseus.Applications.Mixed.Owner
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {a : Item} {j : Nat} {V : View} {m out : Memory} {p : Program}

def owned (a : Item) : List Nat :=
  a.site.root :: a.site.member :: (targetOf a.held).toList

theorem owns : j ∈ owned a ↔ a.owns j := by
  simp only [owned,List.mem_cons,Item.owns,Site.ownsBlock,or_assoc,Option.mem_toList]

def table (V : View) : Table Item where
  id a := a.site.id
  root a := a.site.root
  owned := owned
  dtor _ := some dtorName
  resource γ a := V.own γ a.site a.held
  valid m a := V.valid m a.site a.held ∧ m.blocks[0]? = some none
  cost _ := 1
  contains _ := .head _
  active := fun h => V.active h.1.1
  present := by
    intro m a j h member
    rcases owns.mp member with localBlock|target
    · exact V.present h.1.1 localBlock
    · have live := h.1.2
      rw [target] at live
      obtain ⟨b,allocated,_⟩ := live
      exact ⟨b,allocated.present⟩
  keep := by
    intro m out a h same zero _
    exact ⟨V.keep h.1 (fun j w => same j (owns.mpr w)),zero⟩

theorem gone (valid : (table V).valid m a) (done : Destroyed a.site (targetOf a.held) m out) :
    (table V).Step a m out := by
  refine ⟨done.scopes,done.size,?_,done.runtime,?_,?_,?_⟩
  · have z := valid.2
    have lt := (Array.getElem?_eq_some_iff.mp z).choose
    by_cases w : a.owns 0
    · exact done.expired _ w
    · exact (done.other _ lt w).trans z
  · exact fun j lt outside => done.other j lt (fun h => outside (owns.mpr h))
  · exact fun j h => done.expired j (owns.mp h)
  · intro j lo hi
    rw [done.size] at hi
    have eq : j = m.blocks.size := by omega
    exact eq.symm ▸ done.retired

theorem discharge (destroy : Destroy p V) : (table V).Destructor p := by
  intro m γ k vs a valid room
  refine Rule.consequence (destroy γ m a.site a.held k vs valid.1 room) .rfl ?_
  intro e out ev
  iintro %facts
  ipureintro
  exact ⟨facts.1,gone valid facts.2.2⟩

end Theseus.Applications.Mixed.Owner
