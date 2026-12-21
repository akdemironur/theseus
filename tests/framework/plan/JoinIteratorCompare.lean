import JoinIterator
import Theseus.Framework.Normalize

/-! The three arms have identical indexed judgments. The direct arm
    checks the size continuation separately under each incoming proof.
    The named arm invokes the same lemma twice. The join introduces
    one packet and one application of the continuation proof. -/
noncomputable section
namespace IteratorJoin
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)
variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack} {γ : GName}

theorem named (spec : Caller.Spec p c) (h : Assumptions c a k) :
    Rule γ p (input a k vs) a.m (own c γ a) k vs (result c γ a) := by
  intro hist Φ F next
  by_cases large : a.q.cap < a.n
  · apply grown (vs:=vs) spec h large hist Φ F
    intro e mid w
    simp only [Join.Site.arm,site]
    iintro ⟨W,⟨%r,%facts,A⟩,F⟩
    obtain ⟨rfl,rfl,price,ready⟩ := facts
    simp only [resume]
    iapply readSize (vs:=vs) (γ:=γ) (r:=r) (tag:=true) spec h price ready _ Φ F
      (fun e out w => by rw [List.append_assoc];exact next e out _) $$ [$W $A $F]
  · apply kept (vs:=vs) spec h large hist Φ F
    intro e mid w
    simp only [Join.Site.arm,site]
    iintro ⟨W,⟨%r,%facts,A⟩,F⟩
    obtain ⟨rfl,rfl,price,ready⟩ := facts
    simp only [resume]
    iapply readSize (vs:=vs) (γ:=γ) (r:=r) (tag:=false) spec h price ready _ Φ F
      (fun e out w => by rw [List.append_assoc];exact next e out _) $$ [$W $A $F]

theorem direct (spec : Caller.Spec p c) (h : Assumptions c a k) :
    Rule γ p (input a k vs) a.m (own c γ a) k vs (result c γ a) := by
  cpp_share_terms =>
    intro hist Φ F next
    by_cases large : a.q.cap < a.n
    · apply grown (vs:=vs) spec h large hist Φ F
      let tag := true
      intro e mid w
      simp only [Join.Site.arm,site]
      iintro ⟨W,⟨%r,%facts,A⟩,F⟩
      obtain ⟨rfl,rfl,price,ready⟩ := facts
      simp only [resume]
      have room : mid.blocks.size + 1 ≤ 2^31 := by
        have := h.room
        simp [cost] at price
        omega
      have start : To p (.live (common a k) (.unit :: vs) mid)
          (.live (.eval (Caller.getter a.id sizeName a.atSize) :: k) vs mid) := Segment.one rfl rfl
      iapply start.wp (Caller.Observation.size (b:=r.b) spec ready.name (Changes.refl mid _)
        ready.vector ready.plan h.ordinary room (fun out current plan quiet => by
          iintro ⟨W,A,F⟩
          have done := next (.value (.num r.q.size)) out (events a tag)
          simp only [resume,tag] at done
          iapply done
          unfold result
          iframe W F
          iexists tag,r,mid
          iframe A
          ipureintro
          exact ⟨by rw [ready.size],rfl,ready,price,quiet,current,plan⟩)) $$ [$W $A $F]
    · apply kept (vs:=vs) spec h large hist Φ F
      let tag := false
      intro e mid w
      simp only [Join.Site.arm,site]
      iintro ⟨W,⟨%r,%facts,A⟩,F⟩
      obtain ⟨rfl,rfl,price,ready⟩ := facts
      simp only [resume]
      have room : mid.blocks.size + 1 ≤ 2^31 := by
        have := h.room
        simp [cost] at price
        omega
      have start : To p (.live (common a k) (.unit :: vs) mid)
          (.live (.eval (Caller.getter a.id sizeName a.atSize) :: k) vs mid) := Segment.one rfl rfl
      iapply start.wp (Caller.Observation.size (b:=r.b) spec ready.name (Changes.refl mid _)
        ready.vector ready.plan h.ordinary room (fun out current plan quiet => by
          iintro ⟨W,A,F⟩
          have done := next (.value (.num r.q.size)) out (events a tag)
          simp only [resume,tag] at done
          iapply done
          unfold result
          iframe W F
          iexists tag,r,mid
          iframe A
          ipureintro
          exact ⟨by rw [ready.size],rfl,ready,price,quiet,current,plan⟩)) $$ [$W $A $F]

end IteratorJoin
