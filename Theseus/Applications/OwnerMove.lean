import Theseus.Applications.OwnerNested
noncomputable section
namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {s d : Site} {q r : Point}
  {h next : Holding} {n : Nat} {u v : Nat → Prop}

theorem separate (left : representation.valid m s h) (right : representation.valid m d next) :
    heap γ m ∗ (representation.own γ s h ∗ representation.own γ d next) ⊢
      ⌜Ready m s (targetOf h) ∧ Ready m d (targetOf next) ∧ s.root ≠ d.root ∧ Apart h next⌝ := by
  dsimp only [Unique.View.own,representation]
  iintro ⟨W,⟨A,X⟩,B,Y⟩
  ihave %a := handle.ready left.1 left.2 $$ [$W $A]
  ihave %b := handle.ready right.1 right.2 $$ [$W $B]
  ihave %different := handle.exclusive $$ [$A $B]
  ihave %ne := asset.apart $$ [$X $Y]
  ipureintro
  exact ⟨a,b,different,ne⟩

theorem assign (link : Header.Linked library p) : Assign p representation := by
  intro γ m s d h next k vs ordinary left right room
  apply OrdinaryEffect.inspect (separate left right)
  rintro ⟨dst,src,ne,apart⟩
  obtain ⟨a,b,post⟩ := transferState dst src ne apart
  have update := handle.move (γ := γ) (h := h) (q := targetOf h) (r := targetOf next)
    dst.layout src.layout left.2 a b post ne (fun _ w => w.imp Or.inr Or.inr)
  apply OrdinaryEffect.changed (distinct link dst src ne apart) ordinary room update
  · dsimp only [Unique.View.own,representation]
    cpp_spatial
  · have empty : asset γ none = iprop(emp) := rfl
    have nil : targetOf none = none := rfl
    simp only [movedTo,Unique.View.own,representation,empty,nil]
    cpp_gather
    exact ⟨trivial,trivial,⟨a.layout,a.target⟩,⟨b.layout,b.target⟩,post⟩

theorem selfAssign (link : Header.Linked library p) : SelfAssign p representation := by
  intro γ m s h k vs ordinary valid room
  apply OrdinaryEffect.inspect (inspect valid)
  intro ok
  apply OrdinaryEffect.unchanged (self link ok) ordinary room ok.runtime
  unfold unchanged
  cpp_gather
  have after := keep ok 1
  exact ⟨rfl,rfl,⟨after.layout,after.target⟩,same m 1⟩

end Theseus.Applications.Owner
