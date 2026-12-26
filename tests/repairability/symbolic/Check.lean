import Spec
import Theseus.Repairability.Symbolic

open App Theseus Theseus.Repairability

private def inspect (xs : Cases) (limits : Limits := {}) :=
  discoverSymbolic program editable boundary (xs.map fun q => ⟨q.1,q.2⟩) limits

private def rows := examples.take 2
#guard match (inspect rows).conflict with
  | some (a,b) =>
    a.key == b.key && a.required == some 8 && b.required == some 15 &&
    a.slope == 2 && a.intercept == 0 && b.slope == 1 && b.intercept == 5
  | _ => false

-- Changing 20 to 13 permits the same answer 8 on both paths.
#guard (inspect [exampleAt "_Z7processi" 12 16, exampleAt "_Z7processi" 102 13]).conflict.isNone
#guard (inspect (examples.drop 2)).single.isSome
#guard (inspect [exampleAt "_Z5chaini" 2 7]).rows.any (·.required == some (-2))
#guard (inspect [exampleAt "_Z6squarei" 2 3]).rows.isEmpty
#guard (inspect [exampleAt "_Z11conditionali" 2 3]).rows.isEmpty
#guard (inspect rows {nodes := 2}).cuts.contains "nodes"
#guard (inspect rows {depth := 22}).cuts.contains "depth"

-- Each proof uses a different subset of the same reviewed obligations.
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  let save := fun file text => IO.FS.writeFile (System.FilePath.mk dir / file) text
  let some (a,b) := (inspect rows).conflict | throw (IO.userError "no conflict")
  save "Conflict.lean" (symbolicProof a b 4)
  let some c := (inspect (examples.drop 2)).single | throw (IO.userError "missing divisibility check")
  save "Single.lean" (symbolicSingleProof {c with idx := 2} 4)
  let some d := (inspect (examples.drop 3)).rows[0]? | throw (IO.userError "missing chain")
  save "Chain.lean" (symbolicProof a {d with idx := 3} 4)
  save "Forged.lean" (symbolicProof {a with expression := "(n * 3)"} b 4)
