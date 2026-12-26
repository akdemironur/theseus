import Imported
import Theseus.Repairability.Requirements

open Theseus Theseus.Repairability

private def names := ["_Z6repairii"]
private def view := scalarLens names
private def start (xs : List Int) : State :=
  .live [.invoke ⟨.int,.prvalue,"_Z5routei"⟩ "_Z5routei" (List.range xs.length)]
    (xs.reverse.map Value.num) {}

private def rows : List Row :=
  [([2],10),([12],11),([22],-12),([32],11),([3],13),([99],-7)]

private def scan (xs : List Row) (limits : Limits := {}) :=
  discover App.program names (xs.map fun q => ⟨start q.1,q.2⟩) limits

private def propose (xs : List Row) (limits : Limits := {}) :=
  discoverRequirements xs (scan xs limits)

-- Three distinct answers force two bits. The fourth repeated answer costs no
-- extra messages. Separate visible keys can reuse the very same message.
#guard match propose rows with
  | some w => w.bits == 2 && w.clique.length == 3 &&
    w.encoder.length == 10 && w.decoder.length == 8 &&
    w.complete App.program names view start rows {} &&
    !({w with bits := 1}).complete App.program names view start rows {}
  | _ => false

#guard ((propose (rows.take 2)).map (·.bits)) == some 1
#guard ((propose (rows.take 1)).map (·.bits)) == some 0
#guard (propose (rows ++ [([2],99)])).isNone
#guard (propose rows {arity := 1}).isNone
#guard (propose rows {depth := 1}).isNone
#guard (propose rows {nodes := 1}).isNone

-- A path bypassing the edit has to satisfy the specification too.
#guard match propose rows with
  | some w => !w.complete App.program names view start (rows ++ [([99],0)]) {}
  | _ => false

private def expand (text : String) :=
  (((text.splitOn "namespace Theseus.Repairability\n").getD 1 "").splitOn
    "end Theseus.Repairability").headD ""

-- Define the reviewed statement without importing the checker.
private def spec (w : Requirements) : String :=
  "import Imported\nimport Theseus.Behavior\n\nnamespace App\nopen Theseus\n" ++
  expand (include_str "../../../Theseus/Repairability/Replace.lean") ++
  expand (include_str "../../../Theseus/Repairability/Call.lean") ++
  expand (include_str "../../../Theseus/Repairability/Contract.lean") ++
  expand (include_str "../../../Theseus/Repairability/Channel.lean") ++
  "def editable : List String := " ++ reprStr names ++ "\n" ++
  "def inputs : List (List Int × Int) := " ++ reprStr rows ++ "\n" ++
  "def entry (q : List Int × Int) : State × Int :=\n" ++
  "  (.live [.invoke ⟨.int,.prvalue,\"_Z5routei\"⟩ \"_Z5routei\" (List.range q.1.length)]\n" ++
  "    (q.1.reverse.map Value.num) {},q.2)\n" ++
  "def boundary := scalarLens editable\n" ++ requirementsClaim w

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  let save := fun file text => IO.FS.writeFile (System.FilePath.mk dir / file) text
  let some w := propose rows | throw (IO.userError "no witnesses")
  save "Spec.lean" (spec w)
  save "Proof.lean" (requirementsProof w {})
  -- Omit one order from the table, then mix two different keys in a clique.
  save "Missing.lean" (requirementsProof {w with encoder := w.encoder.drop 1} {})
  let some other := (scan rows).rows.find? (fun p => p.idx == 1 && p.key != w.key)
    | throw (IO.userError "missing evaluation order")
  let routes := w.clique.map fun (r,b,a) =>
    if r.1 == [12] then (r,other.path,other.tail) else (r,b,a)
  save "Forged.lean" (requirementsProof {w with clique := routes} {})
