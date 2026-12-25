import Rules
import Theseus.Interface.Search
import Lean

/-! Suggest evidence for replay. This file is never imported by Proof. -/
namespace Discovery
open Lean Theseus Theseus.Interface

def query (x : App.Input) : Test := ⟨App.start x, App.expected x⟩

def outcome : Outcome → Json
  | .normal n => toJson ("normal",toString n)
  | .terminated s => toJson ("terminated",s)
  | .fault (.ub s) => toJson ("ub",s)
  | .fault (.assertion s) => toJson ("assertion",s)
  | .fault (.unsupported s) => toJson ("unsupported",s)

-- Diagnostic labels only. The checked violation contains the full path.
def forks (p : Program) (arity : Nat) (initial : State) (path : List Nat) : Array Json := Id.run do
  let mut s := initial
  let mut out := #[]
  for (branch,stepNo) in path.zipIdx do
    let next := (successors p arity s).1
    let some t := next[branch]? | break
    if next.length > 1 then
      let label := match s with
        | .live (.eval (.call i name _) :: _) _ _ => s!"{i.atLoc} call {name}"
        | .live (.eval (.binary i op ..) :: _) _ _ => s!"{i.atLoc} binary {op}"
        | _ => "machine choice"
      out := out.push <| Json.mkObj [("step",toJson stepNo),("branch",toJson branch),
        ("arity",toJson next.length),("site",toJson label)]
    s := t
  return out

def constraint : Condition → Json
  | .lit b => toJson b
  | .ask k y n => Json.mkObj [("key",toJson k),("yes",constraint y),("no",constraint n)]
  | .both x y => Json.mkObj [("all",.arr #[constraint x,constraint y])]

def diagnose (arity fuel budget : Nat) (active : Mask) : Except String Json := do
  if App.inputs.isEmpty then throw "empty input domain"
  if App.names.length != App.catalog.dimensions || App.names.eraseDups != App.names then
    throw "catalog dimensions must match unique tool names"
  if active != (List.range App.catalog.dimensions).filter (active.contains ·) then
    throw "choose a sorted mask of existing tools without duplicates"
  let mut rows := #[]
  let mut incomplete := false
  for (x,i) in App.inputs.zipIdx do
    let r := scan App.program (query x) arity fuel budget
    rows := rows.push <| Json.mkObj [
      ("index",toJson i),("input",toJson (reprStr x)),("expected",toJson (App.expected x)),
      ("nodes",toJson r.nodes),("depth",toJson r.depth),("forks",toJson r.forks),
      ("leaves",toJson r.leaves),("first",toJson (r.first.map outcome)),("cuts",toJson r.cuts)]
    if let some (path,o) := r.failure then
      return Json.mkObj [("status",toJson "incorrect"),("rows",.arr rows),
        ("index",toJson i),("path",toJson path),
        ("choices",.arr (forks App.program arity (App.start x) path)),("actual",outcome o)]
    incomplete := incomplete || !r.cuts.isEmpty
  if incomplete then return Json.mkObj [("status",toJson "unknown"),("rows",.arr rows)]
  let c := App.catalog
  let search := fun m => (requirements query (c.library m) App.inputs).search
  let policy := search active
  let core := if policy.isSome then [] else conflictRows App.inputs query (c.library active)
  let blockers := core.filterMap fun i => App.inputs[i]?.map fun x =>
    Json.mkObj [("index",toJson i),("condition",constraint ((c.library active x).compile (App.expected x)))]
  let repair := c.best App.inputs query
  let winner := repair.map fun m => Json.mkObj [
    ("mask",toJson m),("price",toJson (c.cost m)),("table",toJson (search m))]
  return Json.mkObj [
    ("status", toJson (if policy.isSome then "verified" else "insufficient_abstraction")),
    ("rows",.arr rows),("mask",toJson active),("names",toJson App.names),
    ("price",toJson (c.cost active)),("table",toJson policy),("conflict",toJson core),
    ("conditions",toJson blockers),("minimum",toJson winner)]

end Discovery

def main (args : List String) : IO Unit := do
  let arity :: fuel :: budget :: mask ← pure args | throw (IO.userError "missing limits")
  let selected := if mask == ["default"] then App.enabled else mask.map String.toNat!
  let result ← IO.ofExcept (Discovery.diagnose arity.toNat! fuel.toNat! budget.toNat! selected)
  IO.println result.compress
