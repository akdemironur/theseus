import Theseus.Applications.OwnerInvariants
import Theseus.Framework.FieldEffect

noncomputable section
namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {s d : Site} {q r : Point}
  {h new : Holding}

theorem inspect (valid : representation.valid m s h) :
    heap γ m ∗ representation.own γ s h ⊢ ⌜Ready m s (targetOf h)⌝ := by
  dsimp only [Unique.View.own,representation]
  iintro ⟨W,H,-⟩
  iapply handle.ready valid.1 valid.2 $$ [$W $H]

theorem disjoint (valid : representation.valid m s h) :
    heap γ m ∗ (representation.own γ s h ∗ asset γ new) ⊢
      ⌜Ready m s (targetOf h) ∧ Apart h new⌝ := by
  dsimp only [Unique.View.own,representation]
  iintro ⟨W,⟨H,A⟩,B⟩
  ihave %ready := handle.ready valid.1 valid.2 $$ [$W $H]
  ihave %ne := asset.apart $$ [$A $B]
  ipureintro
  exact ⟨ready,ne⟩

theorem observe (link : Header.Linked library p) : Get p representation := by
  intro γ m s q k vs ordinary layout target room
  apply OrdinaryEffect.inspect (handle.ready layout target)
  intro ok
  apply OrdinaryEffect.unchanged (FieldEffect.ordinary (query link ok)) ordinary room ok.runtime
  dsimp only [Unique.observed,representation]
  cpp_gather
  have after := keep ok 1
  exact ⟨rfl,rfl,after.layout,after.target,same m 1⟩

theorem giveUp (link : Header.Linked library p) : Release p representation := by
  intro γ m s h k vs ordinary valid room
  apply OrdinaryEffect.inspect (inspect valid)
  intro ok
  have after := keep (ok.write (r := none) trivial) 2
  have post := updated ok (r := none) trivial (by simp) none 2
  have kept := keepTarget ok.target ok.layout (targetOf h) none
  have change := handle.transfer (γ := γ) (h := none) (q := targetOf h) ok.layout
    trivial after post (fun _ w => .inr w)
  apply OrdinaryEffect.changed (FieldEffect.ordinary (release link ok)) ordinary room change
  · dsimp only [Unique.View.own,representation,asset,targetOf,Option.map_none]
    cpp_spatial
  · dsimp only [released,Unique.View.own,representation,asset,targetOf,Option.map_none]
    cpp_gather
    exact ⟨rfl,rfl,after.layout,kept.transport (fun _ _ lt => Object.holes_at lt 2),post⟩

theorem replaceWith (link : Header.Linked library p) : Reset p representation := by
  intro γ m s h new k vs ordinary valid target room
  apply OrdinaryEffect.inspect (disjoint valid)
  rintro ⟨ok,apart⟩
  have after := keep (exchange ok target apart) 2
  have post := updated ok ok.target (fun j eq own => outside ok j own eq) (targetOf new) 2
  have change := handle.transfer (γ := γ) (h := h) (q := targetOf h) ok.layout
    valid.2 after post (fun _ w => .inr w)
  apply OrdinaryEffect.changed (FieldEffect.ordinary (replace link ok (targetOf new))) ordinary room change
  · dsimp only [Unique.View.own,representation]
    cpp_spatial
  · dsimp only [replaced,Unique.View.own,representation]
    cpp_gather
    exact ⟨rfl,rfl,⟨after.layout,after.target⟩,post⟩

end Theseus.Applications.Owner
