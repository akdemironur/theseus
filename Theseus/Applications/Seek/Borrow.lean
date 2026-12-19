import Theseus.Library.Search.Contract

noncomputable section
namespace Theseus.Applications.Seek
open Library.Search
open Logic Logic.Indexed Logic.Iter Iris Iris.BI
local bi (IProp CppGF)

variable {d : Template} {δ : Symbols} {p : Program} {w : Window d} {m : Memory}
  {γ : GName} {xs : List Int}

theorem suffix (inputs : Inputs w m) (length : w.first + xs.length = w.last) :
    heap γ m ∗ values γ w w.first xs ⊢ ⌜Suffix w m w.first xs⌝ := by
  unfold values
  iintro ⟨W,H⟩
  ihave %cells := borrow.slots $$ [$W $H]
  ipureintro
  refine ⟨inputs,length,?_⟩
  intro j x atIndex
  have here := cells j (.num x) (by rw [List.getElem?_map,atIndex]; rfl)
  simp only [Window.pos,w.scalar] at here
  exact here

end Theseus.Applications.Seek
