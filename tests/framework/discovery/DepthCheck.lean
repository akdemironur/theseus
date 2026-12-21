import Theseus.Framework.Discover
import Staged
open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic
namespace Staged
def selected := cpp_select% (definition program "_Z5stagePii")
open Flow in
run_cmd do
  let p ← analyzePlan "depth" (mkIdent `Staged.selected)
  let [path] := p.paths | throwError "unexpected split"
  let [(i,x),(j,y)] := path.writes | throwError "expected two stores"
  let raw : Val := .read 0 i
  let deep := (List.range 16).foldl (fun v n => Val.op "+" v (.lit (n + 1 : Nat))) raw
  unless i == j && x == deep && y == .op "-" (.read 1 j) raw && p.ret == some i do
    throwError "expression, read version or index mismatch: {repr p}"
  logInfo "checked a left spine of 16 additions and reads at versions zero and one"
end Staged
