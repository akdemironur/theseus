import Theseus.Library.Search.Contract
import Theseus.Library.Search.Raw
import Theseus.Library.Search.Objects
import Theseus.Library.Search.Translation

/-! The symbolic proof is generic in the template dictionary. Its
instances are the selected bodies from the single linked header. -/
noncomputable section
namespace Theseus.Library.Search
open Logic Logic.Indexed Logic.Iter Iris Iris.BI
local bi (IProp CppGF)

variable {d : Template} {δ : Symbols} {p : Program} {w : Window d} {m : Memory}
  {γ : GName} {xs : List Int}

theorem values.suffix (inputs : Inputs w m) (length : w.first + xs.length = w.last) :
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

theorem generic (checked : Matches p d δ) (layout : Layout d) : Spec p d := by
  constructor
  intro γ m k vs w mode xs inputs length phase space
  refine Invocation.observed inputs.data.runtime (values.suffix inputs length) ?_
  intro i order stack data hd
  cases mode with
  | raw => exact Raw.run checked data hd phase space
  | object => exact Objects.run checked layout data hd phase space

theorem implementation (link : Header.Linked library p) (c : Selection) :
    Spec p c.template := generic (linked link c) c.layout

end Theseus.Library.Search
