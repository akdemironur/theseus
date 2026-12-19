import Theseus.Library.Mini.PlanRules
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library.Mini

example : Charge.Call program concretePlan .allocation := charge_rule linked _
example : Charge.Call program concretePlan .copy := charge_rule linked _

-- Failures are distinguishable and only the chosen credit changes.
example : Charge.allocation.code ≠ Charge.copy.code := by decide
example : (Budget.mk 2 1 13).spend .copy = ⟨2,0,13⟩ := rfl
example : (Budget.mk 2 1 13).spend .allocation = ⟨1,1,13⟩ := rfl
example (b : Budget) (ok : 0 < b.left c) : b.spend c ≠ b := by
  intro same
  have progress := Budget.remaining ok
  rw [same] at progress
  omega

example (m : Memory) (q : Plan) (b : Budget) (h : PlanAt m q b)
    (zero : b.left c = 0) (hd : gather order stack = ([.ptr q.loc],vs))
    (dispatch : dispatchPhase m (.loc q.loc) k = .loc q.loc)
    (room : m.blocks.size + 2 ≤ 2^31)
    (safe : escapesCleanup (Library.Catch.object (m.blocks.size+1)) k = false) :
    To program (.live (.invoke i c.name order :: k) stack m)
      (.live (.propagate (Library.Catch.object (m.blocks.size+1)) :: k) vs
        (Library.Dynamic.install (Library.Method.padded m 1)
          (Library.Dynamic.Rollback.errorBlock c.code))) :=
  c.exception linked h zero hd dispatch room safe
