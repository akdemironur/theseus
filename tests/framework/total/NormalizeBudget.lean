import Theseus.Framework.Normalize

namespace Theseus.Tests.NormalizeBudget
open Lean Meta Framework.Normalize

private def rejects (message : String) (action : MetaM Unit) : MetaM Unit := do
  try
    action
  catch ex =>
    let result ← ex.toMessageData.toString
    unless result = message do throwError "unexpected diagnostic {repr result}"
    return
  throwError "expected rejection with {message}"

-- One metadata node contributes exactly one visit and one level of depth.
private def tag (e : Lean.Expr) : Lean.Expr := .mdata {} e

set_option maxRecDepth 4096 in
run_meta do
  let mut deep := mkRawNatLit 0
  for _ in [:2047] do deep := tag deep
  let (result, c) ← prepare deep
  unless result.equal deep && c.depth = 2048 && c.visited = 2048 do
    throwError "wrong inclusive path limit"
  rejects "normalization budget exceeded" do discard <| prepare (tag deep)

-- Share the two input branches to keep the fixture small. A subtraction
-- tree with n leaves expands to n literals and 3*(n-1) application/constant
-- occurrences. Read the bits after the leading 1 to build 62500 leaves.
run_meta do
  let sub := mkApp2 (mkConst ``Nat.sub)
  let zero := mkRawNatLit 0
  let mut tree := zero
  for i in (List.range 15).reverse do
    tree := sub tree tree
    if (62500 : Nat).testBit i then tree := sub tree zero
  let wide := tag (tag (tag tree))
  let (result, c) ← prepare wide false
  unless result.equal wide && c.visited = 250000 && c.depth < 100 do
    throwError "wrong inclusive occurrence limit"
  rejects "normalization budget exceeded" do discard <| prepare (tag wide) false

run_meta do
  let add := mkApp2 (mkConst ``Nat.add)
  let term (n : Nat) :=
    let s := add (mkBVar 0) (mkRawNatLit n)
    mkLambda `x .default (mkConst ``Nat) (add s s)
  let (result, c) ← prepare (term 1) true true
  unless result.equal (term 1) && c.visited = 15 && c.depth = 6 && c.binders = 1 &&
      c.scopes = 2 && c.hits = 1 && c.reused = 1 && c.mismatches > 0 do
    throwError "wrong binder traversal or bucket selection {repr c}"
  check (term 2)
  unless (← inferType result).equal (← inferType (term 2)) do
    throwError "control changed type"
  rejects "normalization changed expression" (validate result (term 2))
  rejects "unresolved normalization term" do discard <| prepare (mkBVar 0)

end Theseus.Tests.NormalizeBudget
