import Theseus.Framework.DiscoverPaths

namespace Theseus.Framework.Buffer.Discovery.Synthetic
open Mutable.Flow

private def phase : Val := .op "==" (.var "phase") (.lit 4)
private def path (tests : List (Val × Bool)) (next : Val) (index : Val := .var "index")
    (writes : List (Val × Val) := []) : Path :=
  ⟨tests, [("phase", .lit 2), ("saved", next), ("index", index)], writes⟩

private def facts (paths : List Path) (entry : Int := 4) : Except String (List String) :=
  let p : Plan := { (default : Plan) with
    len := "size", guard := .op "<" (.lit 2) (.var "size"),
    locals := [("phase", .lit entry), ("saved", .lit 7), ("index", .lit 2)], paths }
  (Space.ofPlan p).implications [] default

private def read : Val := .read 0 (.var "index")
private def capture := path [(phase,true)] read
private def carry := path [(phase,false)] (.var "saved")
private def two : Val := .op "==" (.var "index") (.lit 2)

run_meta do
  let .ok fs := facts [capture,carry] | throwError "bad synthetic plan"
  Lean.logInfo m!"capture and carry {fs}"
  let hasRead := fun (xs : List String) => xs.any (·.contains " = cell xs ")
  let initial := "(((↑s.2.1 : Int) = (4)) → (s.2.2.1 + (-7)) = (0 : Int))"
  unless hasRead fs && fs.contains initial do
    throwError "lost read or initializer"
  let .ok gs := facts [path [(phase,true),(two,true)] read,
    path [(phase,true),(two,false)] read,carry] | throwError "bad multiple capture plan"
  unless hasRead gs do throwError "lost two captures"
  for paths in [
      [capture, path [(phase,false)] (.var "saved") (.lit 1)],
      [capture, path [(phase,false)] (.read 0 (.lit 2))],
      [capture, path [(phase,false)] (.lit 0)],
      [capture, path [] (.var "saved")],
      [path [(phase,true)] (.read 1 (.var "index")) (.var "index") [(.lit 2,.lit 9)], carry],
      [carry]] do
    let .ok hs := facts paths | throwError "bad control"
    if hasRead hs then throwError "spurious capture {hs}"
  let .ok hs := facts [capture, carry] 2 | throwError "bad entry"
  if hasRead hs || hs.contains initial then throwError "unreachable or uninitialized {hs}"
end Theseus.Framework.Buffer.Discovery.Synthetic
