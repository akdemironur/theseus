import Lean

/-! Read one declaration's body from a trusted local olean. Count syntax
    occurrences by propagating path multiplicities over raw expression
    nodes. No proof terms are elaborated and no constants are unfolded. -/
open Lean

namespace Multiplicity

structure Node where
  term : Expr
  children : List (Nat × Nat)
  span : Nat
  deriving Inhabited

/-- The weight on an edge is its contribution to binder depth. -/
private def edges : Expr → List (Expr × Nat)
  | .app f x => [(f,0),(x,0)]
  | .lam _ t b _ | .forallE _ t b _ => [(t,0),(b,1)]
  | .letE _ t v b _ => [(t,0),(v,0),(b,1)]
  | .proj _ _ x | .mdata _ x => [(x,0)]
  | _ => []

/-- Children first. Identical raw subterms can be combined because no
    resolution of bound variables or semantic sharing is attempted. -/
private def graph (root : Expr) : IO (Array Node) := do
  let mut ids : ExprStructMap Nat := {}
  let mut nodes : Array Node := #[]
  let mut todo := [(root,false)]
  while let (e,finish) :: rest := todo do
    todo := rest
    if ids.contains e then continue
    if finish then
      let mut children := []
      let mut span := 1
      for (child,w) in edges e do
        let some j := ids.get? child | throw <| IO.userError "order"
        children := (j,w) :: children
        span := span + nodes[j]!.span
      ids := ids.insert e nodes.size
      nodes := nodes.push ⟨e,children.reverse,span⟩
    else
      todo := (e,true) :: todo
      for (child,_) in edges e do todo := (child,false) :: todo
  return nodes

private def label (x : Expr) : String :=
  let head := x.getAppFn
  let base := match head with
    | .const n _ => toString n
    | .bvar i => s!"#{i}"
    | .proj n i _ => s!"{n}.{i}"
    | _ => head.ctorName
  if x.isApp then s!"{base}/{x.getAppNumArgs}" else base

structure Flow where
  incoming : Nat := 0
  paths : Nat := 0
  depth : Nat := 0
  binders : Nat := 0
  deriving Inhabited

structure Totals where
  nodes : Nat
  depth : Nat
  binders : Nat
  uniqueRaw : Nat
  deriving ToJson, BEq

/-- Each distinct edge position contributes all paths to its parent,
    even when a function and its argument point to the same child. -/
def count (root : Expr) : IO (Totals × Json) := do
  if root.hasFVar || root.hasMVar || root.hasLooseBVars then
    throw <| IO.userError "open body"
  let ns ← graph root
  let mut flow := Array.replicate ns.size ({} : Flow)
  flow := flow.set! (ns.size-1) {paths := 1, depth := 1}
  let mut total := 0
  let mut depth := 0
  let mut binders := 0
  let mut spare := 0
  let mut byKind : Std.HashMap String Nat := {}
  let mut costs : Array (Nat × Nat) := #[]
  let mut leaves : Array (Nat × Nat) := #[]
  for offset in [:ns.size] do
    let i := ns.size-1-offset
    let u := flow[i]!
    if u.paths == 0 then throw <| IO.userError "disconnected"
    total := total + u.paths
    depth := max depth u.depth
    binders := max binders u.binders
    let n := ns[i]!
    let k := n.term.ctorName
    byKind := byKind.insert k (byKind.getD k 0 + u.paths)
    if n.term.isConst then leaves := leaves.push (u.paths,i)
    if u.incoming > 1 then
      let extra := (u.incoming-1) * n.span
      spare := spare + extra
      costs := costs.push (extra,i)
    for (j,w) in n.children do
      if j >= i then throw <| IO.userError "bad edge"
      let v := flow[j]!
      flow := flow.set! j ⟨v.incoming + 1, v.paths + u.paths,
        max v.depth (u.depth+1), max v.binders (u.binders+w)⟩
  -- Sum of incoming counts times child spans is the sum of (span-1)
  -- over all nodes. Removing one copy per non-root leaves rootSpan-|V|.
  unless total == ns.back!.span && total == ns.size + spare do
    throw <| IO.userError "inconsistent path, span or excess counts"
  let rank := fun (a b : Nat × Nat) => a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
  let describe := fun (item : Nat × Nat) =>
    let i := item.2
    let u := flow[i]!
    let n := ns[i]!
    Json.mkObj [("head",toJson (label n.term)), ("id",toJson i),
      ("paths",toJson u.paths), ("incoming",toJson u.incoming), ("span",toJson n.span),
      ("extra",toJson ((u.incoming-1) * n.span)),
      ("children",toJson (n.children.map fun (j,_) => label ns[j]!.term))]
  let top := fun xs => (((Array.qsort xs rank).take 10).map describe)
  return (⟨total,depth,binders,ns.size⟩, Json.mkObj [
    ("repeated",toJson costs.size), ("extra",toJson spare),
    ("byKind",toJson (byKind.toList.mergeSort fun a b => a.1 < b.1)),
    ("largestContributions",toJson (top costs)), ("popularConstants",toJson (top leaves))])

def controls : IO Unit := do
  let atom := mkConst ``Nat
  let twice := mkApp atom atom
  let (diamond,_) ← count (mkApp twice twice)
  unless diamond == ⟨7,3,0,3⟩ do throw <| IO.userError "parallel edges"
  let one := mkForall `a .default atom (mkBVar 0)
  let (scope,_) ← count (.letE `v one one (mkLambda `b .default atom (mkBVar 1)) false)
  unless scope == ⟨10,3,2,6⟩ do throw <| IO.userError "binder paths"

end Multiplicity

def main (args : List String) : IO Unit := do
  Multiplicity.controls
  let name :: files := args | throw <| IO.userError "expected declaration and files"
  if files.isEmpty then throw <| IO.userError "expected a file"
  for file in files do
    let (data,_) ← readModuleData ⟨file⟩
    let [decl] := data.constants.toList.filter (·.name.toString == name)
      | throw <| IO.userError "missing or ambiguous declaration"
    let some e := decl.value? (allowOpaque := true) | throw <| IO.userError "missing body"
    let (summary,origins) ← Multiplicity.count e
    IO.println (Json.mkObj [("file",toJson file), ("name",toJson name),
      ("totals",toJson summary), ("origins",origins)]).compress
