import OpenProvider

/-! Check the application spine of each row in an already checked finite
    provider. Proof identity is stricter than equality of propositions.
    An application of Table.create is no substitute for the body proof. -/
namespace ProviderRows
open Lean Meta Theseus.Framework Theseus.Framework.Finite Theseus.Logic

structure Row where
  key : String
  before : Int
  after : Int
  result : Int
  route : String
  deriving Inhabited

private def requireHead (e : Expr) (n : Name) (arity : Nat) : MetaM (Array Expr) := do
  let t := e.consumeMData
  unless t.isAppOfArity n arity do
    throwError "expected {n} at arity {arity}, got {t.getAppFn.constName?} at {t.getAppNumArgs}"
  return t.getAppArgs

/-- Follow only the two live children of eachCons. Require the actual
    nil proof at the end of each action or state dimension. -/
private def children (e : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut items := #[]
  let mut tail := e
  for _ in [:n] do
    let args ← requireHead tail ``eachCons 6
    items := items.push args[4]!
    tail := args[5]!
  discard <| requireHead tail ``eachNil 2
  return items

/-- T and F select a branch, B opens a scope, S skips, W writes and
    R returns. Only the last argument of each nonterminal rule is the
    continuation. The trace budget does not bound program execution. -/
private def route (body : Expr) : MetaM String := do
  let mut e := body
  let mut result := ""
  for _ in [:32] do
    let t := e.consumeMData
    if t.isAppOfArity ``Ready.ret 11 then return result.push 'R'
    if t.isAppOfArity ``Ready.take 13 then result := result.push 'T'
    else if t.isAppOfArity ``Ready.pass 13 then result := result.push 'F'
    else if t.isAppOfArity ``Ready.scope 8 then result := result.push 'B'
    else if t.isAppOfArity ``Ready.update 10 then
      let step := t.getAppArgs[8]!.consumeMData
      if step.isAppOfArity ``Source.Updates.skip 3 then result := result.push 'S'
      else if step.isAppOfArity ``Source.Updates.assign 8 then result := result.push 'W'
      else throwError "unreviewed private update at {result}"
    else throwError "unexpected body argument at {result}"
    e := t.appArg!
  throwError "row path budget exceeded"

private def matchRow (program link header leaf : Expr) (row : Row) : MetaM Unit := do
  let args ← requireHead leaf.consumeMData.eta ``Direct.prove 13
  let actual ← requireHead args[7]! ``Definition.link 4
  let selected ← requireHead actual[2]! ``checked 3
  let lookup ← requireHead selected[1]! ``definition 2
  let key ← requireHead lookup[1]! ``refName 1
  unless program.equal args[0]! && program.equal actual[1]! && link.equal actual[3]! &&
      actual[0]!.equal header && lookup[0]!.equal header && key[0]!.equal args[1]! do
    throwError "changed selection or link"
  for (idx,want) in [(1,toExpr row.key),(3,toExpr row.before),(4,toExpr row.after),(5,toExpr row.result)] do
    let argument := args[idx]!
    unless !argument.hasFVar && !argument.hasMVar && (← isDefEq argument want) do
      throwError "row mismatch in {row.key}, argument {idx}"
  let path ← route args[12]!
  unless path == row.route do throwError "expected {row.route}, saw {path} for {row.key}"

private def leaves (model program term : Expr) (states actions : Nat) : MetaM (Array Expr) := do
  let args ← requireHead term ``Table.mk 9
  unless args[2]!.isConstOf ``Direct && args[3]!.equal model && args[4]!.equal program do
    throwError "changed table inputs"
  discard <| requireHead args[5]! ``Sound.mk 9
  let mut rows := #[args[6]!] ++ (← children args[7]! states)
  for group in ← children args[8]! actions do rows := rows ++ (← children group states)
  return rows

/-- The expected transition table is written independently of the Lean
    model. Rows are in table constructor order, including all releases. -/
private def expected : Array Row := Id.run do
  let mut rows := #[Row.mk "stack_open" 0 1 1 "WR"]
  for i in [1:8] do rows := rows.push ⟨"stack_close",i,0,0,"WR"⟩
  for (key,bit) in [("push_zero",0),("push_one",1)] do
    for i in [1:8] do
      if i < 4 then rows := rows.push ⟨key,i,2*i+bit,1,"FSWR"⟩
      else rows := rows.push ⟨key,i,i,0,"TBR"⟩
  rows := rows.push ⟨"stack_pop",1,1,2,"TBR"⟩
  for i in [2:8] do
    rows := rows.push ⟨"stack_pop",i,i/2,i%2,if i%2 == 0 then "FSTBWR" else "FSFSWR"⟩
  rows := rows.push ⟨"stack_size",1,1,0,"TBR"⟩
  for i in [2:8] do
    rows := rows.push ⟨"stack_size",i,i,if i < 4 then 1 else 2,if i < 4 then "FSTBR" else "FSFSR"⟩
  return rows

private def refusal (reason : String) (act : MetaM Unit) : MetaM Unit := do
  let rejected ← try
    act
    pure false
  catch ex =>
    unless (← ex.toMessageData.toString).contains reason do throw ex
    pure true
  unless rejected do throwError "accepted control {reason}"
  logInfo m!"rejected {reason}"

def inspect (operations model : Name) (verbose : Bool) : MetaM Unit := do
  let .thmInfo provider ← getConstInfo operations | throwError "missing public provider"
  lambdaTelescope provider.value fun binders body => do
    unless binders.size == 2 do throwError "expected program and link"
    let rows ← leaves (mkConst model) binders[0]! body 7 4
    unless rows.size == 36 && expected.size == rows.size do throwError "wrong row count"
    for leaf in rows, row in expected do
      matchRow binders[0]! binders[1]! (mkConst ``BitStack.header) leaf row
      if verbose then logInfo m!"{row.key} {row.before} {row.after} {row.result} {row.route}"
    if !verbose then return
    let checkRow := matchRow binders[0]! binders[1]! (mkConst ``BitStack.header)
    -- Both failed pushes have identical words, responses and guard paths.
    refusal "row mismatch in push_zero, argument 1" (checkRow rows[18]! expected[11]!)
    refusal "row mismatch in push_one, argument 4"
      (checkRow rows[15]! { expected[15]! with after := 2 })
    refusal "row mismatch in stack_pop, argument 5"
      (checkRow rows[22]! { expected[22]! with result := 0 })
    refusal "expected FSFSWR, saw FSTBWR for stack_pop"
      (checkRow rows[23]! { expected[23]! with route := "FSFSWR" })
    -- Same proposition as the original proof, no direct body at this use.
    let prior := mkApp2 (mkConst operations) binders[0]! binders[1]!
    let projected ← mkAppM ``Table.create #[prior]
    let ty ← inferType rows[0]!
    unless ← isDefEq ty (← inferType projected) do throwError "proxy type mismatch"
    let masked := mkLet `unused ty rows[0]! projected
    unless ← isDefEq ty (← inferType masked) do throwError "masked proxy type mismatch"
    for (label, probe) in [("projection", projected), ("dead body", masked)] do
      refusal "expected Theseus.Framework.Finite.Direct.prove" (checkRow probe expected[0]!)
      logInfo m!"checked {label} control"

set_option maxHeartbeats 8000000 in
run_meta inspect ``BitStack.operations ``BitStack.api true

end ProviderRows
