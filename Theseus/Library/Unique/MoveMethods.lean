import Theseus.Library.Unique.Move
import Theseus.Library.Unique.Assignment
import Theseus.Library.Unique.Methods

/-! Separation implies the distinct-root and disjoint-pointee premises
of the concrete body. These do not become extra client assumptions. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program}

theorem assign_spec (link : Header.Linked library p) : Assign p concrete := by
  intro γ m s d h r k vs ordinary dst src room i order stack hd
  have read : heap γ m ∗ (concrete.own γ s h ∗ concrete.own γ d r) ⊢
      ⌜Ready m s (targetOf h) ∧ Ready m d (targetOf r) ∧ s.root ≠ d.root ∧ Apart h r⌝ := by
    dsimp only [View.own,concrete]
    iintro ⟨W,⟨H,A⟩,G,B⟩
    ihave %first := handle.ready dst.1 dst.2 $$ [$W $H]
    ihave %second := handle.ready src.1 src.2 $$ [$W $G]
    ihave %ne := handle.exclusive $$ [$H $G]
    ihave %apart := asset.apart $$ [$A $B]
    ipureintro
    exact ⟨first,second,ne,apart⟩
  apply Rule.inspect read
  rintro ⟨first,second,ne,apart⟩
  refine Rule.lift (out := assignMem m s d (targetOf h) (targetOf r)) (exit := .value (.loc s.loc))
    (assign link first second ne apart hd ordinary room) ?_
  obtain ⟨a,b⟩ := assign_ready first second ne apart
  have post := assign_post first second ne
  have change := handle.move (γ := γ) (h := h) (q := targetOf h) (r := targetOf r)
    first.layout second.layout dst.2 a b post ne (fun _ w =>
      w.imp (fun e => .inr e) (fun e => .inr e))
  have zero : asset γ none = iprop(emp) := rfl
  have nil : targetOf none = none := rfl
  simp only [movedTo,View.own,concrete,zero,nil]
  iintro ⟨W,⟨H,A⟩,G,B⟩
  imod change $$ [$W $H $G $A] with ⟨W,H,G⟩
  imodintro
  iframe W H G B
  ipureintro
  exact ⟨True.intro,True.intro,⟨a.layout,a.target⟩,⟨b.layout,b.target⟩,post⟩

theorem self_spec (link : Header.Linked library p) : SelfAssign p concrete := by
  intro γ m s h k vs ordinary valid room i order stack hd
  have read : heap γ m ∗ concrete.own γ s h ⊢ ⌜Ready m s (targetOf h)⌝ := by
    dsimp only [View.own,concrete]
    iintro ⟨W,H,-⟩
    iapply handle.ready valid.1 valid.2 $$ [$W $H]
  apply Rule.inspect read
  intro ready
  refine Rule.lift (out := Method.padded m 1) (exit := .value (.loc s.loc))
    (assign_self link ready hd ordinary room) ?_
  unfold unchanged
  iintro ⟨W,H⟩
  imodintro
  iframe H
  isplitl [W]
  · iapply heap.transport _ (get_ready ready).runtime $$ W
    intro j b hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  ipureintro
  exact ⟨rfl,rfl,⟨(get_ready ready).layout,(get_ready ready).target⟩,get_post m⟩

end Theseus.Library.Unique
