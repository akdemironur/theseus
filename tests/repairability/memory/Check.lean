import Lean.Elab.Command
import Buffers
import Theseus.Repairability.Finite
import Theseus.Repairability.Candidate
import Theseus.Repairability.Footprint
import Theseus.Repairability.DiscoveryFinite

open Theseus Theseus.Repairability

private def payload := "_Z7payloadPh"
private def store := "_Z5storePiS_"
private def reads (n : Nat) : Footprint := {regions := [{arg := 0, count := n}]}
private def writeOnly : Footprint := {regions := [{arg := 0, read := false, write := true}]}
private def aliases : Footprint := {regions := [{arg := 0, read := false, write := true},{arg := 1}]}
private def test (name : String) (n expected : Int) : Interface.Test :=
  ⟨.live [.invoke ⟨.int,.prvalue,name⟩ name [0]] [.num n] {},expected⟩
private def scan (target : String) (fp : Footprint) (tests : List Interface.Test) (domain : List Act) :=
  discoverActions Buffers.program [target] (fp.lens [target]) tests domain

private def parse := [test "_Z5parsei" 0 0, test "_Z5parsei" 1 1]
private def values : List Act := [(0,[]),(1,[])]
private def inspect := [test "_Z7inspecti" 0 77, test "_Z7inspecti" 1 57]
private def effects : List Act := [(7,[7]),(5,[7])]
private def publish := [test "_Z7publishi" 0 0, test "_Z7publishi" 1 1]
private def writes : List Act := [(0,[0]),(0,[1])]

private def casesOf (tests : List Interface.Test) : Cases :=
  tests.map fun q => (q.start, q.expected)

-- Materialize the untrusted search result as data. The kernel independently
-- checks the proposed paths and tables, without evaluating the search itself.
run_cmd do
  for (name,r) in [("tagConflict",scan payload (reads 1) parse values),
      ("payloadTable",scan payload (reads 2) parse values),
      ("publishConflict",scan store writeOnly publish writes),
      ("aliasTable",scan store aliases inspect effects)] do
    let proposal ← match r.conflict,r.candidate with
      | some tree, none => pure ("ConflictTree := " ++ tree.term)
      | none, some t => pure ("Table := " ++ reprStr t)
      | _,_ => throwError "No search result for {name}"
    let text := s!"private def {name} : {proposal}"
    let .ok cmd := Lean.Parser.runParserCategory (← Lean.getEnv) `command text
      | throwError "Invalid proposal for {name}"
    Lean.Elab.Command.elabCommand cmd

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

-- Both packets start with the same tag. Restricting the observation
-- to a single byte rules out all implementations in this response domain.
theorem tagOnly : Impossible Buffers.program [payload] (casesOf parse)
    ((reads 1).lens [payload]) (fun a => a ∈ values) :=
  noTable 2 2 tagConflict (by decide +kernel)

-- Reading the second byte admits a concrete implementation, whose actual
-- return, post-state, free and caller result are checked on both inputs.
theorem withPayload : Admissible Buffers.program (casesOf parse) ((reads 2).lens [payload])
    (fun a => a ∈ values) ∧ Correct Buffers.program (casesOf parse) := by
  apply Candidate.verified (names := [payload]) (t := payloadTable)
    (fallback := (0,[])) (arity := 2) (fuel := 256)
  · exact Candidate.finiteLegal_sound (by decide +kernel)
  · decide +kernel

-- Both pointers have the same address. A shared write without reading
-- the old value cannot preserve two distinct original contents.
theorem writeConflict : Impossible Buffers.program [store] (casesOf publish)
    (writeOnly.lens [store]) (fun a => a ∈ writes) :=
  noTable 2 2 publishConflict (by decide +kernel)

-- The same two initial cell values occur in both tests. Relative pointer
-- offsets are sufficient to tell whether a write changes the observed cell.
theorem aliasSensitive : Admissible Buffers.program (casesOf inspect) (aliases.lens [store])
    (fun a => a ∈ effects) ∧ Correct Buffers.program (casesOf inspect) := by
  apply Candidate.verified (names := [store]) (t := aliasTable)
    (fallback := (7,[7])) (arity := 2) (fuel := 256)
  · exact Candidate.finiteLegal_sound (by decide +kernel)
  · decide +kernel

private def refused (r : ActionReport) (why : String) : Bool :=
  r.conflict.isNone && r.candidate.isNone && r.cuts.contains why

#guard refused (scan payload (reads 2) [test "_Z7expiredi" 0 0] values) "unsupported call"
#guard refused (scan payload (reads 2) [test "_Z9truncatedi" 0 0] values) "unsupported call"
#guard refused (scan store writeOnly publish [(0,[1,2])]) "invalid action"
#guard refused (scan payload (reads 2) parse [(0,[1])]) "invalid action"

#print axioms tagOnly
#print axioms withPayload
#print axioms writeConflict
#print axioms aliasSensitive
