import Fixture
import Theseus.Repairability.Candidate
import Theseus.Repairability.DiscoveryFinite

open Theseus Theseus.Repairability

private def edits := ["_Z5inneri","_Z5outerii"]
private def invoke (x : Int) : State :=
  .live [.invoke ⟨.int,.prvalue,"decode"⟩ "_Z6decodei" [0]] [.num x] {}
private def cases_ : Cases := [(invoke 0,1),(invoke 1,0)]
private def domain : List Act := [(0,[]),(1,[])]
private def view := scalarLens edits
private def scan := discoverActions App.program edits view
  (cases_.map fun q => ⟨q.1,q.2⟩) domain

private def table : Table := [
  (("_Z5inneri", [0]), 0, []),
  (("_Z5outerii", [0, 9]), 1, []),
  (("_Z5inneri", [1]), 1, []),
  (("_Z5outerii", [1, 9]), 0, [])]

#guard scan.candidate == some table
private def candidate := Candidate.build App.program edits table (0,[])
private def patched : Program :=
  match candidate with
  | .ok c => replaceBodies App.program edits c.replacement
  | .error _ => App.program

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem actualRepair : Admissible patched cases_ view (fun a => a ∈ domain) ∧ Correct patched cases_ := by
  apply Candidate.verified (names := edits) (t := table) (fallback := (0,[]))
    (arity := 2) (fuel := 256)
  · exact Candidate.finiteLegal_sound (by decide +kernel)
  · decide +kernel

#print axioms actualRepair

-- Bad proposals include dead rows, an omitted (fallback-valued) call,
-- incomplete orders, and a wrong shared response even when the concrete
-- implementation still satisfies both expected results.
private def verify (rows : Table) (arity := 2) :=
  Candidate.verify patched edits view cases_ rows (0,[]) arity 256
#guard !verify []
#guard !verify ((("_Z5inneri",[8]),0,[]) :: table)
#guard !verify table.tail
#guard !verify table 1
#guard !verify ((("_Z5inneri",[0]),1,[]) :: table.tail)
#guard !Candidate.verify patched edits view [] table (0,[]) 2 256
#guard !Candidate.verify patched edits (fun _ => none) cases_ table (0,[]) 2 256
#guard !Candidate.verify App.program edits view cases_ table (0,[]) 2 256
#guard !Candidate.finiteLegal domain table (2,[])
#guard !Candidate.scalarLegal table (0,[0])
example : ∀ k, (Candidate.policy table (0,[]) k).2 = [] :=
  Candidate.scalarLegal_sound (by decide +kernel)

private def build (t : Table) := (Candidate.build App.program edits t (0,[])).toOption
#guard (build []).isNone
#guard (build (table ++ table)).isNone
#guard (build ((("missing",[0]),0,[]) :: table)).isNone
#guard (build ((("_Z5inneri",[]),0,[]) :: table.tail)).isNone
#guard (build ((("_Z5inneri",[0]),2^32,[]) :: table.tail)).isNone
#guard (build ((("_Z5inneri",[0]),0,[1]) :: table.tail)).isNone

-- The constant case has no redundant branches.
#guard match Candidate.build App.program ["_Z5inneri"] [(("_Z5inneri",[0]),1,[])] (1,[]) with
  | .ok c => !c.source.contains "if" && c.source.contains "return 1;"
  | .error _ => false

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "Expected one output directory")
  let c ← IO.ofExcept candidate
  -- Validate the rendered body independently of the synthesis module.
  let spec := "import Fixture\nnamespace App\nopen Theseus\n" ++ c.definitionText ++
    "end App\n"
  IO.FS.writeFile (System.FilePath.mk out / "Spec.lean") spec
  IO.FS.writeFile (System.FilePath.mk out / "patch.cpp") c.source
