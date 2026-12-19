import Theseus.Library.Reverse.Results

open Theseus Theseus.Logic Theseus.Library.Reverse

example : Spec program source.fn := spec

-- A declaration with the right name but different bound variables
-- cannot satisfy the source equation, even before the proof is applied.
example : ¬ ({source with iId := "other"} : Source).Matches program := by
  intro h
  have bodies := congrArg Func.body (Option.some.inj (matches_program.symm.trans h))
  have unequal : source.func.body ≠ ({source with iId := "other"} : Source).func.body := by
    intro eq
    have bad := congrArg (fun body => match body with
      | Stmt.block (.seq (.decl param _ :: _) :: _) => param.id
      | _ => "") eq
    exact (by decide : "d2" ≠ "other") bad
  exact unequal bodies

example : OutcomeOf program (.normal 42) := witness
example : ¬ OutcomeOf program (.normal 1) := by
  rw [exact_result]
  intro e
  exact (by decide : (1 : Int) ≠ 42) (Outcome.normal.inj e)
example : ¬ VerifiedMain program (· = 41) (fun _ => False) := wrong_result (by decide)
