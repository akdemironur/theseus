import Theseus.Logic.RefSpec

/-! Fallthrough from nested scalar blocks. Control chooses the next
    integer value. The suffix runs only after the entered block has
    actually ended. This rule cannot abandon a local or bypass a return. -/
namespace Theseus.Framework
open Logic

def Fallthrough (p : Program) (id : String) (n : Int) (s : Stmt)
    (ss : List Stmt) (z r : Int) : Prop :=
  ∀ u : Source.Slot id, ∃ y,
    Exec p s (u.atValue n) (u.atValue y) ∧ Source.Body p id y ss z r

variable {id : String} {n z y r : Int} {p : Program} {s yes no : Stmt}
  {ss : List Stmt} {e : Expr} {P : Prop}

theorem Fallthrough.resume (run : Fallthrough p id n (.block [s]) ss z r) :
    Source.Body p id n (.block [s] :: ss) z r := by
  intro u k vs
  obtain ⟨_,step,tail⟩ := run u
  exact To.compose (step _ _) (tail u k vs)

theorem Fallthrough.update (step : Source.Updates p id n s y) (tail : Source.Body p id y ss z r) :
    Fallthrough p id n s ss z r :=
  fun u => ⟨y,step u,tail⟩

theorem Fallthrough.scope (run : Fallthrough p id n s ss z r) :
    Fallthrough p id n (.block [s]) ss z r := by
  intro u
  obtain ⟨v,step,tail⟩ := run u.enter
  refine ⟨v,?_,tail⟩
  intro k vs
  exact To.compose Arguments.block ((step _ _).trans (To.leave rfl))

theorem Fallthrough.branch (test : Source.Test p (Source.single id n) e P)
    (hit : P → Fallthrough p id n yes ss z r) (miss : ¬P → Fallthrough p id n no ss z r) :
    Fallthrough p id n (.branch e yes no) ss z r := by
  classical
  intro u
  by_cases h : P
  · obtain ⟨v,step,tail⟩ := hit h u
    refine ⟨v,?_,tail⟩
    intro k vs
    let choose := Instr.choose e.info [.exec yes] [.exec no]
    refine To.step (u := .live (.eval e :: choose :: k) vs (u.atValue n)) rfl rfl ?_
    refine To.compose (test _ (u.valid n) (inferInstance : Decidable P) _ _) ?_
    rw [decide_eq_true h]
    exact To.compose (To.choose (b := true) rfl) (step k vs)
  · obtain ⟨v,step,tail⟩ := miss h u
    refine ⟨v,?_,tail⟩
    intro k vs
    let choose := Instr.choose e.info [.exec yes] [.exec no]
    refine To.step (u := .live (.eval e :: choose :: k) vs (u.atValue n)) rfl rfl ?_
    refine To.compose (test _ (u.valid n) (inferInstance : Decidable P) _ _) ?_
    rw [decide_eq_false h]
    exact To.compose (To.choose (b := false) rfl) (step k vs)

end Theseus.Framework
