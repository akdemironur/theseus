import MixIteratorCore

/-! Inline the two physical applications of the observer. This syntax
    contributes no proof constant to either branch. -/
noncomputable section
namespace IteratorJoin.Mix
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

macro "iter_expand " spec:ident h:ident a:ident p:ident k:ident vs:ident γ:ident : tactic =>
  `(tactic| (
    intro hist Φ F next
    by_cases large : ($a).q.cap < ($a).n
    · apply grown (vs:=$vs) $spec $h large hist Φ F
      let tag := true
      intro e mid w
      simp only [Join.Site.arm,site]
      iintro ⟨W,⟨%r,%facts,A⟩,F⟩
      obtain ⟨hx,hy,price,ready⟩ := facts
      subst e
      subst w
      simp only [resume]
      have room : mid.blocks.size + 1 ≤ 2^31 := by
        have := ($h).room
        simp [cost] at price
        omega
      have start : To $p (.live (common $a $k) (.unit :: $vs) mid)
          (.live (.eval (Caller.getter ($a).id sizeName ($a).atSize) :: $k) $vs mid) := Segment.one rfl rfl
      iapply start.wp (Caller.Observation.size (b:=r.b) (pos:=($a).atSize) $spec ready.name
        (γ:=$γ) (vs:=$vs) (w:=hist ++ events $a tag) (Φ:=Φ) (R:=F) (Changes.refl mid _)
        ready.vector ready.plan ($h).ordinary room (fun out current plan quiet => by
          iintro ⟨W,A,F⟩
          have done := next (.value (.num r.q.size)) out (events $a tag)
          simp only [resume,tag] at done
          iapply done
          unfold result
          iframe W F
          iexists tag,r,mid
          iframe A
          ipureintro
          exact ⟨by rw [ready.size],rfl,ready,price,quiet,current,plan⟩)) $$ [W A F]
      iframe
    · apply kept (vs:=$vs) $spec $h large hist Φ F
      let tag := false
      intro e mid w
      simp only [Join.Site.arm,site]
      iintro ⟨W,⟨%r,%facts,A⟩,F⟩
      obtain ⟨hx,hy,price,ready⟩ := facts
      subst e
      subst w
      simp only [resume]
      have room : mid.blocks.size + 1 ≤ 2^31 := by
        have := ($h).room
        simp [cost] at price
        omega
      have start : To $p (.live (common $a $k) (.unit :: $vs) mid)
          (.live (.eval (Caller.getter ($a).id sizeName ($a).atSize) :: $k) $vs mid) := Segment.one rfl rfl
      iapply start.wp (Caller.Observation.size (b:=r.b) (pos:=($a).atSize) $spec ready.name
        (γ:=$γ) (vs:=$vs) (w:=hist ++ events $a tag) (Φ:=Φ) (R:=F) (Changes.refl mid _)
        ready.vector ready.plan ($h).ordinary room (fun out current plan quiet => by
          iintro ⟨W,A,F⟩
          have done := next (.value (.num r.q.size)) out (events $a tag)
          simp only [resume,tag] at done
          iapply done
          unfold result
          iframe W F
          iexists tag,r,mid
          iframe A
          ipureintro
          exact ⟨by rw [ready.size],rfl,ready,price,quiet,current,plan⟩)) $$ [W A F]
      iframe))

end IteratorJoin.Mix
