import One

/-! Synthetic launcher records only. No generated statement is evaluated.
    Import the local launcher in a separate module directory. -/
namespace InvocationProfileControls
open Lean

private def reject (message : String) (action : IO α) : IO Unit := do
  try
    let _ ← action
    pure ()
  catch e =>
    if (toString e).contains message then return
    throw e
  throw (IO.userError s!"accepted invalid input for {message}")

private def profile (id : String) : IO Profile := do
  let [p] := profiles.filter (·.id == id) | throw (IO.userError s!"unknown {id}")
  return p

private def summary (stem : String) (roles : List String) (install : String)
    (fuel : Option Nat) : String :=
  let extra := match fuel with
    | none => []
    | some n => [("fuel",toJson n),("proof",toJson "checked"),("replay",toJson "leanchecker -v")]
  let names := roles.map (fun name => "InvokeCases." ++ stem ++ "." ++ name)
  (Json.mkObj ([("schema",toJson "theseus.invoke/1"),("root",toJson ("InvokeCases." ++ stem))] ++
    extra ++ [("install",toJson install),("declarations",toJson names)])).compress

private def statement (stem role : String) (fuel : Nat) : String :=
  let tag := if role == "selected" then "def " else "theorem "
  let body := if role == "witness" then s!"Library.Execution.witness {fuel} (by decide +kernel)" else "fixture"
  let text := tag ++ stem ++ "." ++ role ++ " :=\n  " ++ body
  (Json.mkObj [("schema",toJson "theseus.invoke-source/1"),("source",toJson text)]).compress

private def records (stem : String) (roles : List String) (fuel : Nat) : List String :=
  roles.map (fun n => statement stem n fuel)

private def examples : IO Unit := do
  let award ← profile "award"
  let roles := ["caller","selected","body","linked","lookup","witness","verified","safe","outcome"]
  let serial := records "Award" roles 180
  let report := summary "Award" roles "closed" (some 180)
  let sample := serial ++ [report]
  let _ ← award.exports false sample
  reject "unexpected installer" (award.exports true [])
  reject "wrong export report" (award.exports false
    (serial ++ [summary "Erase" roles "closed" (some 180)]))
  reject "wrong export report" (award.exports false
    (serial ++ [summary "Award" roles.reverse "closed" (some 180)]))
  reject "wrong exported declaration" (award.exports false (serial.reverse ++ [report]))
  reject "wrong export report" (award.exports false (sample ++ [report]))
  reject "wrong export report" (award.exports false
    (serial ++ [summary "Award" roles "required" (some 180)]))
  reject "wrong execution budget" (award.exports false (records "Award" roles 179 ++ [report]))
  let audit := ["outcome","verified","safe","witness","linked","lookup","body","caller"].map
    ("matched InvokeCases.Award." ++ ·)
  award.checkAudit audit
  reject "wrong endpoint" (award.checkAudit audit.tail)
  reject "wrong endpoint" (award.checkAudit ("matched InvokeCases.Award.caller" :: audit.tail))
  reject "wrong endpoint" (award.checkAudit ("matched InvokeCases.Erase.outcome" :: audit.tail))
  let queue ← profile "queue"
  let openRoles := roles.take 6
  let qs := records "Queue" openRoles 1200
  let _ ← queue.exports false (qs ++ [summary "Queue" openRoles "required" (some 1200)])
  reject "wrong export report" (queue.exports false
    (qs ++ [summary "Queue" openRoles "closed" (some 1200)]))
  let closed := ["installed","verified","safe","outcome"]
  let supply := records "Queue" closed 0 ++ [summary "Queue" closed "closed" none]
  let providers := ["construct","pop","size","destroy"].map ("Theseus.Applications.Bounded." ++ ·)
  let _ ← queue.exports true (supply ++ [(toJson providers).compress])
  reject "wrong export report" (queue.exports true supply)
  reject "wrong export report" (queue.exports true (supply ++ [(toJson providers.reverse).compress]))
  let mixed ← profile "combined"
  let calls := ["caller","selected","lookup","linked","witness"]
  let consumer := records "CombinedAB" calls 512 ++ [summary "CombinedAB" calls "required" none]
  let _ ← mixed.exports false consumer
  reject "wrong export report" (mixed.exports false
    (records "CombinedAB" openRoles 512 ++ [summary "CombinedAB" openRoles "required" none]))
  queue.explicitReport true [(toJson providers).compress]
  award.explicitReport false []
  reject "unexpected explicit report" (queue.explicitReport true [])
  reject "unexpected explicit report" (queue.explicitReport true [(toJson providers.reverse).compress])
  reject "unexpected explicit report" (award.explicitReport false [report])
  reject "wrong invocation role" (award.render false "cpp_invoke Erase test" ["fixture"])
  reject "wrong invocation role" (queue.render true "cpp_invoke Queue test" ["fixture"])
  reject "expected one invocation" (award.render false "cpp_invoke A test\ncpp_install B test\n" ["fixture"])

#eval examples
end InvocationProfileControls
