import Theseus.Logic.GuardModel
import Lean.Elab.Tactic.Decide

/-! Derived open rules. Definitional equality is only used at one instruction
or at a cutpoint. No bound or schedule occurs in these rules. -/

namespace Theseus.Logic.Guard
open RollbackTrace
open CoreLife (outgoing)

def live : State → Bool
  | .live .. => true
  | .final .. => false

def front (p : Program) (s : State) := (outgoing p s).headD s
def alt (p : Program) (s : State) := (outgoing p s).tail.headD s

variable {p : Program} {s t : State} {w u : List Event}

theorem instruction (hs : live s)
    (only : outgoing p s = [front p s])
    (obs : observe s (front p s) = w)
    (tail : Segment p (front p s) t u) :
    Segment p s t (w ++ u) := by
  cases s with
  | final => contradiction
  | live => exact (Segment.one only obs).trans tail

theorem silent (hs : live s)
    (only : outgoing p s = [front p s])
    (obs : observe s (front p s) = [])
    (tail : Segment p (front p s) t u) :
    Segment p s t u :=
  instruction hs only obs tail

theorem splitOrder (hs : live s)
    (both : outgoing p s = [front p s,alt p s])
    (oa : observe s (front p s) = [])
    (ob : observe s (alt p s) = [])
    (left : To p (front p s) t) (right : To p (alt p s) t) :
    To p s t := by
  cases s with
  | final => contradiction
  | live => exact To.fork both oa ob left right

theorem done (eq : s = t) : To p s t := eq ▸ .refl

/- Kernel reflexivity with a backtracking guard, following CoreLife.Repair.local_eq. -/
open Lean Meta Elab Tactic in
scoped elab "guard_eq" : tactic =>
  closeMainGoalUsing `guard_eq fun goal _ => do
    let goal ← instantiateMVars goal
    let some (_,lhs,rhs) := goal.eq? | throwError "expected equality"
    unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) lhs rhs do
      throwError "not definitionally equal"
    withOptions (Elab.async.set · false) <| mkAuxTheorem goal (← mkEqRefl rhs)

scoped macro "guard_next" : tactic =>
  `(tactic| (refine silent ?_ ?_ ?_ ?_
             · guard_eq
             · guard_eq
             · guard_eq))

scoped macro "guard_block" : tactic =>
  `(tactic| (repeat first | (refine done ?_; guard_eq) | guard_next))

scoped macro "guard_fork" : tactic =>
  `(tactic| (refine splitOrder ?_ ?_ ?_ ?_ ?_ ?_
             · guard_eq
             · guard_eq
             · guard_eq
             · guard_eq))

end Theseus.Logic.Guard
