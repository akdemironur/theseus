import Theseus.Library.Unique.Spec
import Theseus.Library.Unique.CreateMethods
import Theseus.Library.Unique.MoveConstructor
import Theseus.Library.Unique.DestroyMethod
import Theseus.Library.Unique.MoveMethods

/-! A single proof for every successful header link. The source
permission survives the nested release in the move constructor. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program}

theorem move_spec (link : Header.Linked library p) : Move p concrete := by
  intro γ f m d i h k vs pending type valid prior ordinary room
  have inspect : heap γ m ∗ (reservation γ f ∗ concrete.own γ d h) ⊢
      ⌜Ready m d (targetOf h)⌝ := by
    dsimp only [View.own,concrete]
    iintro ⟨W,-,H,-⟩
    iapply handle.ready valid.1 valid.2 $$ [$W $H]
  apply Rule.inspect inspect
  intro ready
  obtain ⟨out,path,post,ok,cleared⟩ := move (k := k) (vs := vs) link pending type ready
    prior ordinary room
  refine Rule.lift (out := out) (exit := .fall) path ?_
  have zero : asset γ none = iprop(emp) := rfl
  have nil : targetOf none = none := rfl
  simp only [View.own,concrete,nil,zero]
  iintro ⟨W,R,H,A⟩
  imod handle.create_move pending ready.layout prior post ok cleared $$ [$W $R $H] with ⟨W,D,S⟩
  imodintro
  iframe W D S A
  ipureintro
  exact ⟨True.intro,True.intro,post,⟨ok.layout,ok.target⟩,cleared.layout,cleared.target⟩

theorem implementation (link : Header.Linked library p) : Spec p concrete :=
  ⟨empty_spec link,adopt_spec link,move_spec link,get_spec link,release_spec link,
    reset_spec link,assign_spec link,self_spec link,destroy_spec link⟩

end Theseus.Library.Unique
