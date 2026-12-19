import Theseus.Logic.ReturnRules
import Theseus.Logic.ManyRules
import Theseus.Logic.IndexedRules

/-! An integer-valued test with a literal early return. Branching consumes
the actual test result. Both paths retain the post-call store. -/
namespace Theseus.Framework
open Logic

structure ResultGuard where
  position : String
  literalSite : String
  answer : Int

namespace ResultGuard

variable (g : ResultGuard) {p : Program} {m : Memory} {k : Code} {vs : Stack}
  {e : Expr} {v : Int}

def test : Info := ⟨.bool,.prvalue,g.position⟩
def result : Info := ⟨.int,.prvalue,g.literalSite⟩
def early := Stmt.block [.ret (some (.lit g.result g.answer))]
def statement (e : Expr) := Stmt.branch (.cast g.test "IntegralToBoolean" e) g.early .skip

def after (k : Code) :=
  .cast g.test "IntegralToBoolean" :: .choose g.test [.exec g.early] [.exec .skip] :: k

theorem enter :
    To p (.live (.exec (g.statement e) :: k) vs m)
      (.live (.eval e :: g.after k) vs m) := by
  refine To.step (u := .live (.eval (.cast g.test "IntegralToBoolean" e) ::
    .choose g.test [.exec g.early] [.exec .skip] :: k) vs m) rfl rfl ?_
  exact Segment.one rfl rfl

theorem choose {b : Bool} (truth : (v != 0) = b) :
    To p (.live (g.after k) (.num v :: vs) m)
      (.live (.exec (if b then g.early else .skip) :: k) vs m) := by
  refine To.step (u := .live (.choose g.test [.exec g.early] [.exec .skip] :: k)
    (boolean b :: vs) m) ?_ rfl ?_
  · change [applyCast g.test "IntegralToBoolean" _ (.num v :: vs) m] = _
    have cast : castValue m g.test.ty "IntegralToBoolean" (.num v) = .ok (boolean b) := by
      rw [← truth]; rfl
    simp [applyCast,pop,cast,Theseus.checked,Bind.bind,Except.bind]
    rfl
  cases b
  · exact To.choose (b:=false) rfl
  · exact To.choose (b:=true) rfl

theorem continueAt (zero : v = 0) :
    To p (.live (g.after k) (.num v :: vs) m) (.live k vs m) :=
  (g.choose (b:=false) (v:=v) (by simp [zero])).trans (Exec.skip _ _)

/-- The newly entered branch has no declarations. Its exit removes only
that empty scope and starts cleanup of the enclosing block, skipping the
pending statement. The outer resources are still required. -/
theorem returnAt (fallback : Stmt) (nonzero : v ≠ 0)
    (value : literal g.result g.answer = .num g.answer) :
    To p (.live (g.after (.exec fallback :: .leave :: k)) (.num v :: vs) m)
      (.live (.leave :: .jump .ret :: k) (.num g.answer :: vs) m) := by
  have read : Eval p (.lit g.result g.answer) m.enter (.num g.answer) m.enter :=
    value ▸ Eval.lit
  refine (g.choose (b:=true) (v:=v) (bne_iff_ne.mpr nonzero)).trans ?_
  refine Arguments.block.trans ((Arguments.ret read).trans ?_)
  exact (Arguments.jumpScope rfl).trans (Segment.one rfl rfl)

end ResultGuard
end Theseus.Framework
