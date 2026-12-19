-- Included inside the generated client's namespace. Checking an Option Int
-- avoids any dependence on a separate module's DecidableEq for Outcome.
private def normal : Option Outcome → Option Int
  | some (.normal n) => some n
  | _ => none

private theorem normal_eq {o : Option Outcome} {n : Int} (h : normal o = some n) :
    o = some (.normal n) := by
  match o with
  | none => contradiction
  | some (.normal _) => exact congrArg (fun z => some (Outcome.normal z)) (Option.some.inj h)
  | some (.fault _) | some (.terminated _) => contradiction
