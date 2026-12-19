import Theseus.Library.Dynamic.Handler
import Theseus.Library.Dynamic.RollbackProgram

/-! Link array_rollback.cpp by checking its full try block, catch
parameter, return expression and source positions. The loop-free
handler uses the general clause-interruption and unwind contract. -/
namespace Theseus.Library.Dynamic.Rollback
open Logic

def info (col : Nat) (ty : Ty := .int) : Info :=
  ⟨ty,.prvalue,s!"examples/library/array_rollback.cpp:3:{col}"⟩

def first := [Expr.lit (info 25) 5]
def failed := Expr.cond (info 28) (.lit (info 28 .bool) 1)
  (.raise (info 35 .void) (some (.lit (info 41) 17))) (.lit (info 46) 0)
def last := [Expr.lit (info 49) 7]
def body := attempt (info 5 .void) (info 14 (.ptr .int)) (info 24 (.array .int 4))
  (.lit (info 22) 4) (first ++ failed :: last)
def fallback := Expr.lit ⟨.int,.prvalue,"examples/library/array_rollback.cpp:7:10"⟩ 0

set_option maxRecDepth 4096 in
theorem entry : Entry rollbackProgram body "d0" "examples/library/array_rollback.cpp:5:12"
    fallback := rfl

theorem throwing {p : Program} : Raises p failed (before base 4 [5]) 17 :=
  conditional Eval.lit Eval.lit rfl rfl (by decide)

theorem verified : VerifiedMain rollbackProgram (· = 17) (fun _ => False) := by
  refine verify entry ?_
  intro γ
  exact rule (es := first) (rest := last) (n := 4) (t := 4) rfl Eval.lit rfl
    (.cons (fun _ => Eval.lit) .nil) (by decide) throwing (by decide) (by decide)
    (by decide) rfl rfl

theorem safe (s : State) (path : Reaches rollbackProgram .all (initial rollbackProgram) s) :
    match s with
    | .live .. => ∃ t, Step rollbackProgram .all s t
    | .final (.normal n) => n = 17
    | .final (.terminated _) | .final (.fault _) => False := by
  have result := adequacy verified s path
  cases s with
  | live => exact result
  | final o => cases o <;> exact result

theorem only {o : Outcome} (path : OutcomeOf rollbackProgram o) : o = .normal 17 :=
  verified.only path

end Theseus.Library.Dynamic.Rollback
