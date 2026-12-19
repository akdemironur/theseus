import Theseus.Library.Unique.Contract
import Theseus.Library.Unique.Transfer
import Theseus.Library.Unique.Release
import Theseus.Library.Unique.Reset

/-! Link the abstract interface to the imported class. A method can be
called in a larger program with an arbitrary caller frame. All release
and reset permissions are obtained from the original caller. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def concrete : View where
  live := Layout
  hold := handle
  address := Layout.address
  bound := fun l => ⟨l.bound,l.before⟩
  present := by
    intro m s j l own
    rcases own with rfl|rfl
    · exact ⟨_,l.header⟩
    · obtain ⟨_,h⟩ := l.member
      exact ⟨_,h⟩
  active := fun l => ⟨_,l.header,rfl⟩
  distinct := handle.exclusive
  frame := Layout.preserve
  outside := Layout.outside
  separate := Layout.separate

variable {p : Program}

theorem get_spec (link : Header.Linked library p) : Get p concrete := by
  intro γ m s q k vs ordinary l target room i order stack hd
  apply Rule.inspect (handle.ready l target)
  intro h
  refine Rule.lift (out := Method.padded m 1) (exit := .value (ptr q))
    (get link h hd (ordinary _ _) room) ?_
  dsimp only [observed,concrete]
  iintro ⟨W,H⟩
  imodintro
  iframe H
  isplitl [W]
  · iapply heap.transport _ (get_ready h).runtime $$ W
    intro j b hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  ipureintro
  exact ⟨rfl,rfl,(get_ready h).layout,(get_ready h).target,get_post m⟩

theorem release_spec (link : Header.Linked library p) : Release p concrete := by
  intro γ m s h k vs ordinary valid room i order stack hd
  have read : heap γ m ∗ concrete.own γ s h ⊢ ⌜Ready m s (targetOf h)⌝ := by
    dsimp only [View.own,concrete]
    iintro ⟨W,H,-⟩
    iapply handle.ready valid.1 valid.2 $$ [$W $H]
  apply Rule.inspect read
  intro ready
  refine Rule.lift (out := releaseMem m s (targetOf h)) (exit := .value (ptr (targetOf h)))
    (release link ready hd (ordinary _ _) room) ?_
  have after := release_ready ready
  have post := release_post ready
  have kept := ready.target.transport (out := releaseMem m s (targetOf h))
    (fun j eq lt => post.other j lt
      (fun own => ready.not_owned j (.inr own) eq) (by simp))
  have change := handle.transfer (γ := γ) (h := none) (q := targetOf h) ready.layout
    trivial after post (fun _ w => .inr w)
  dsimp only [released,View.own,concrete,asset,targetOf,Option.map_none] at change ⊢
  iintro ⟨W,H,A⟩
  imod change $$ [$W $H] with ⟨W,H⟩
  imodintro
  iframe W H A
  ipureintro
  exact ⟨rfl,rfl,after.layout,kept,post⟩

theorem reset_spec (link : Header.Linked library p) : Reset p concrete := by
  intro γ m s h new k vs ordinary valid target room i order stack hd
  have read : heap γ m ∗ (concrete.own γ s h ∗ asset γ new) ⊢
      ⌜Ready m s (targetOf h) ∧ Apart h new⌝ := by
    dsimp only [View.own,concrete]
    iintro ⟨W,⟨H,A⟩,B⟩
    ihave %ready := handle.ready valid.1 valid.2 $$ [$W $H]
    ihave %ne := asset.apart $$ [$A $B]
    ipureintro
    exact ⟨ready,ne⟩
  apply Rule.inspect read
  rintro ⟨ready,ne⟩
  refine Rule.lift (out := resetMem m s (targetOf h) (targetOf new)) (exit := .value .unit)
    (reset link ready (targetOf new) hd (ordinary _ _) room) ?_
  have after := reset_ready ready target ne
  have post := reset_post ready (targetOf new)
  have change := handle.transfer (γ := γ) (h := h) (q := targetOf h) ready.layout
    valid.2 after post (fun _ w => .inr w)
  dsimp only [replaced,View.own,concrete]
  iintro ⟨W,⟨H,A⟩,B⟩
  imod change $$ [$W $H $A] with ⟨W,H⟩
  imodintro
  iframe W H B
  ipureintro
  exact ⟨rfl,rfl,⟨after.layout,after.target⟩,post⟩

end Theseus.Library.Unique
