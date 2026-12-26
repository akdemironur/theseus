-- Include the UTF-8 fixture's generated Imported.olean in LEAN_PATH.
import Imported
import Theseus.Repairability.Inhabited

open Theseus Theseus.Repairability

private def editable :=
  (App.program.funcs.filter (·.name.endsWith "8in_rangeii")).map Func.name

private def invoke (lead : Int) : State :=
  .live [.invoke ⟨.int,.prvalue,App.symbol⟩ App.symbol [0,1]] [.num 128,.num lead] {}

private def cases_ : Cases := [(invoke 224,0),(invoke 225,1)]
private def zeroBody (_ : String) : Stmt :=
  .block [.ret (some (.lit ⟨.int,.prvalue,"0"⟩ 0))]

set_option maxRecDepth 16000
set_option maxHeartbeats 25000000

example : editable.length = 1 := by decide +kernel

-- A real replacement satisfies the edit restrictions. It is impossible
-- to satisfy both output requirements even though the edit class is inhabited.
theorem canReplace :
    ∃ body, Admissible (replaceBodies App.program editable body)
      cases_ (scalarLens editable) (fun a => a.2 = []) := by
  refine ⟨zeroBody, inhabited_sound (policy := fun _ => (0,[]))
    (arity := 2) (fuel := 100) (fun _ => rfl) ?_⟩
  decide +kernel

-- A forged response must be rejected even when it matches an expected result.
example : inhabited (replaceBodies App.program editable zeroBody)
    cases_ (scalarLens editable) (fun _ => (1,[])) 2 100 = false := by decide +kernel

-- Incomplete coverage of the possible orders cannot certify a body.
example : inhabited (replaceBodies App.program editable zeroBody)
    cases_ (scalarLens editable) (fun _ => (0,[])) 1 100 = false := by decide +kernel

#print axioms canReplace
#print axioms Theseus.StateMatch.sound
