import Lean

/-! Structural measurements of compiled expressions. Read a single module
    payload at a time. No declaration is added to a proof environment. -/
open Lean

namespace Terms

structure Size where
  nodes : Nat := 0
  depth : Nat := 0
  binders : Nat := 0
  deriving Inhabited, BEq, ToJson

/-- Count the edge to a binder's body only on that edge. Neither its
    type nor its definition gains access to the new variable. -/
def join (children : List Size) : Size :=
  children.foldl (fun acc child =>
    ⟨acc.nodes + child.nodes, max acc.depth (child.depth + 1), max acc.binders child.binders⟩)
    ⟨1,1,0⟩

def Size.under (s : Size) : Size := { s with binders := s.binders + 1 }

/-- The context stores the binder declaration with its body replaced by
    a constant. This retains binder names, types, values and flags. -/
abbrev Scope := List ExprStructEq
abbrev Memo := Std.HashMap (Scope × ExprStructEq) Size

partial def visit (e : Expr) (scope : Scope) : StateM Memo Size := do
  let scope := if e.hasLooseBVars then scope else []
  let key : Scope × ExprStructEq := (scope, e)
  if let some hit := (← get)[key]? then return hit
  let size ← match e with
    | .app f a => pure (join [← visit f scope, ← visit a scope])
    | .lam x t b i =>
      let s : ExprStructEq := mkLambda x i t (mkSort .zero)
      pure (join [← visit t scope, (← visit b (s :: scope)).under])
    | .forallE x t b i =>
      let s : ExprStructEq := mkForall x i t (mkSort .zero)
      pure (join [← visit t scope, (← visit b (s :: scope)).under])
    | .letE x t v b n =>
      let s : ExprStructEq := Expr.letE x t v (mkSort .zero) n
      pure (join [← visit t scope, ← visit v scope, (← visit b (s :: scope)).under])
    | .mdata _ b | .proj _ _ b => pure (join [← visit b scope])
    | _ => pure (join [])
  modify fun m => m.insert key size
  return size

def measure (e : Expr) : IO Json := do
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then throw <| IO.userError "open expression"
  let (stats, seen) := (visit e []).run {}
  return Json.mkObj [("expanded", toJson stats), ("distinct", toJson seen.size)]

def controls : IO Unit := do
  let n := mkConst ``Nat
  let i := mkBVar 0
  let double := Expr.letE `x n (mkRawNatLit 7) (mkApp2 (mkConst ``Nat.add) i i) false
  let (stats, seen) := (visit double []).run {}
  unless stats == ⟨8,4,1⟩ && seen.size == 7 do
    throw <| IO.userError "repeated argument"
  let check := do
    let _ ← visit (mkLambda `x .default n i) []
    let _ ← visit (mkLambda `x .default (mkConst ``Bool) i) []
    visit (mkLambda `x .default n i) []
  let (one, contexts) := check.run {}
  unless one == ⟨3,2,1⟩ && contexts.size == 6 do
    throw <| IO.userError "wrong binder identity"
  let nested := mkForall `x .default (mkForall `y .default n n)
    (mkForall `z .default n n)
  let (both, _) := (visit nested []).run {}
  unless both == ⟨7,3,2⟩ do throw <| IO.userError "binder depth"
  let rejected ← try
      discard <| measure i
      pure false
    catch _ => pure true
  unless rejected do throw <| IO.userError "open root accepted"

def inspect (file : System.FilePath) : IO Json := do
  let (data, _) ← readModuleData file
  let mut entries := #[]
  for decl in data.constants do
    let type ← measure decl.type
    let body ← match decl.value? (allowOpaque := true) with
      | some e => measure e
      | none => pure Json.null
    entries := entries.push (Json.mkObj [("name", toJson decl.name.toString),
      ("type", type), ("body", body), ("theorem", toJson decl.isTheorem)])
  return Json.mkObj [("path", toJson file.toString), ("declarations", toJson entries),
    ("imports", toJson (data.imports.map (·.module.toString)))]

end Terms

def main (args : List String) : IO Unit := do
  Terms.controls
  if args == ["--test"] then
    IO.println "sharing, binder scope, binder depth and open root checked"
    return
  if args.isEmpty || args.eraseDups != args then
    throw <| IO.userError "supply distinct module paths"
  for name in args do
    IO.println (← Terms.inspect ⟨name⟩).compress
