import Decoder
import Calls
import Theseus.Repairability.DiscoveryFinite

open Theseus Theseus.Repairability

private def test (name : String) (args : List Int) (expected : Int) : Interface.Test :=
  ⟨.live [.invoke ⟨.int,.prvalue,name⟩ name (List.range args.length)]
    (args.reverse.map Value.num) {},expected⟩

private def bad := [test "_Z6acceptii" [224,128] 0, test "_Z6acceptii" [225,128] 1]
private def names := ["_Z8in_rangeii"]
private def find (lim : Limits) := discover Decoder.program names bad lim

-- Argument evaluation order is hidden from the callee, including when
-- arguments are evaluated in a different order from their declaration.
#guard match (find {}).conflict with
  | some (a,b) => a.key == ("_Z8in_rangeii",[225,128]) && a.key == b.key &&
      a.idx == 0 && b.idx == 1 && a.path != b.path && a.expected != b.expected
  | none => false
#guard (find {arity := 1}).conflict.isNone && (find {arity := 1}).cuts == ["arity"]
#guard (find {nodes := 8}).conflict.isNone && (find {nodes := 8}).cuts == ["nodes"]
#guard (find {depth := 6}).conflict.isNone && (find {depth := 6}).cuts == ["depth"]
#guard (discover Decoder.program ["_Z5firstii"] bad).conflict.isNone

private def edits := ["_Z3fixi"]
private def run (tests : List Interface.Test) (domain : List Int := [0,1])
    (editable : List String := edits) (limits : Limits := {}) :=
  discoverActions Calls.program editable (scalarLens editable) tests (domain.map (·,[])) limits

-- Missing argument binding blocks the proposed cut before any body can run.
private def missingArg := [test "_Z3fixi" [] 1]
#guard (run missingArg).cuts == ["invalid invocation"]
#guard (discover Calls.program edits missingArg).cuts == ["invalid invocation"]

-- Two occurrences of the same call must agree. Treating them as independent
-- choices would incorrectly accept a sum of 1.
private def repeated := [test "_Z5twicei" [7] 1]
#guard match (run repeated).conflict with
  | some (.branch k [.leaf a,.leaf b]) =>
    k == ("_Z3fixi",[7]) && [a,b].all (fun t => t.legs.length == 2 &&
      t.legs.all (fun l => l.key == k))
  | _ => false

-- A distinct function with the same arguments may answer differently.
#guard match (run [test "_Z4pairi" [7] 1] [0,1] ["_Z3fixi","_Z5otheri"]).candidate with
  | some t => t.length == 2 && t.lookup ("_Z3fixi",[7]) != t.lookup ("_Z5otheri",[7])
  | none => false
#guard match (run [test "_Z6nestedi" [0] 1]).candidate with
  | some t => t.lookup ("_Z3fixi",[0]) == some (1,[]) && t.lookup ("_Z3fixi",[1]) == some (1,[])
  | none => false

-- The two callers want different final values but can agree on the callee's
-- return. Changing one final value makes the shared choice inconsistent.
private def callers (z : Int) := [test "_Z4lefti" [7] z, test "_Z5righti" [7] 16]
#guard (run (callers 13) [8,15]).candidate == some [(("_Z3fixi",[7]),8,[])]
#guard (run (callers 20) [8,15]).conflict.isSome

-- No single pair of callers suffices to detect this three-way conflict.
private def three := [0,1,2].map (fun x => test "_Z6excepti" [x] 1)
#guard [0,1,2].all fun i => (run (three.eraseIdx i) [0,1,2]).candidate.isSome
#guard match (run three [0,1,2]).conflict with
  | some t => t.inputs.length == 3
  | none => false

private def cut (r : ActionReport) (reason : String) :=
  r.candidate.isNone && r.conflict.isNone && r.cuts.contains reason

#guard cut (run repeated (limits := {depth := 5})) "depth"
#guard cut (run repeated (limits := {nodes := 1})) "nodes"
#guard cut (run repeated []) "empty action domain"
#guard cut (discoverActions Calls.program edits (fun _ => none) repeated [(0,[])]) "unsupported call"
#guard cut (discoverActions Calls.program edits (scalarLens edits) repeated [(0,[1])]) "invalid action"
