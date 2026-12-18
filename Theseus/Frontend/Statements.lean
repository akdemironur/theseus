import Theseus.Frontend.Expressions

namespace Theseus.Frontend
open Lean (Json)

/-- Clang determines whether the materialized object strictly outlives its
    full-expression. Follow direct binding and non-static member access only. -/
private def extendsTemporary (id : String) : Nat → Json → Bool
  | 0, _ => false
  | n + 1, j =>
    match kind j, children j with
    | "MaterializeTemporaryExpr", [_] =>
      str j "storageDuration" == "automatic" && str (field j "extendingDecl") "id" == id
    | "ExprWithCleanups", [x] | "ParenExpr", [x] => extendsTemporary id n x
    | "MemberExpr", [x] => !flag j "isArrow" && extendsTemporary id n x
    | "ImplicitCastExpr", [x] | "CXXStaticCastExpr", [x] =>
      str j "castKind" == "NoOp" && extendsTemporary id n x
    | _, _ => false

private def localDecl (s : Source) (idx : Index) (j : Json) : Check Stmt := do
  checkAttributes s j
  if kind j == "TypeAliasDecl" || kind j == "TypedefDecl" then
    let _ ← readTy s idx j 32 (qual j)
    return .skip
  unless kind j == "VarDecl" do s.reject j "unsupported declaration"
  unless (str j "storageClass").isEmpty && (str j "tls").isEmpty do
    s.reject j "non-automatic local"
  let p ← binding s idx j
  let [init] := children j | s.reject j "expected one initializer for a local variable"
  if usesDecl p.id 513 init then s.reject j "self-reference in local initializer"
  if p.isRef && extendsTemporary p.id 512 init then
    let e ← expr s {idx with extending := some p.id} init
    let inner := match e with | .cleanup _ x => x | x => x
    return .decl p (.cast e.info "ExtendTemporary" inner)
  let direct := match p.ty with | .record _ => !p.isRef | _ => false
  return .decl p (← fullExpr s idx init direct)

/-- C++ gives each controlled substatement an implicit block scope. -/
private def withScope : Stmt → Stmt
  | .block xs => .block xs
  | x => .block [x]

private def catchParam (s : Source) (idx : Index) (handler decl : Json) :
    Check (Option Param) := do
  if (kind decl).isEmpty then return none
  unless kind decl == "VarDecl" do s.reject handler "invalid catch parameter"
  checkAttributes s decl
  let p ← binding s idx decl
  unless p.ty == .int && !(qual decl).endsWith "&&" do
    s.reject decl "expected an int or int& catch parameter"
  -- Even catch(int) has a declaration identity in Clang's dump.
  let id := if p.id.isEmpty then "catch." ++ str handler "id" else p.id
  return some {p with id}

def stmt (s : Source) (idx : Index) : Nat → Json → Check Stmt
  | 0, j => s.reject j "statement nesting limit"
  | depth + 1, j => do
    let sub := stmt s idx depth
    let read := expr s idx
    match kind j, children j with
    | "CompoundStmt", xs => return .block (← xs.mapM sub)
    | "DeclStmt", xs => return .seq (← xs.mapM (localDecl s idx))
    | "NullStmt", [] => return .skip
    | "ReturnStmt", [x] => return .ret (some (← read x))
    | "ReturnStmt", [] => return .ret none
    | "BreakStmt", [] => return .brk
    | "ContinueStmt", [] => return .cont
    | "CXXTryStmt", body :: handlers =>
      unless kind body == "CompoundStmt" && !handlers.isEmpty do
        s.reject j "expected a try block and handlers"
      let cases ← handlers.mapM fun h => do
        let [decl, block] := children h | s.reject h "invalid catch clause"
        unless kind h == "CXXCatchStmt" && kind block == "CompoundStmt" do
          s.reject h "expected a catch clause"
        pure (← catchParam s idx h decl, ← sub block)
      return .attempt (← sub body) cases
    | "IfStmt", xs =>
      if flag j "isConstexpr" || flag j "isConsteval" then
        s.reject j "compile-time conditional"
      let n := (flag j "hasInit").toNat + (flag j "hasVar").toNat
      let pre ← (xs.take n).mapM sub
      let (test, yes, no) ← match xs.drop n with
        | [test, yes] => pure (test, yes, Stmt.skip)
        | [test, yes, no] => do pure (test, yes, withScope (← sub no))
        | _ => s.reject j "unsupported if statement"
      let branch := Stmt.branch (← read test) (withScope (← sub yes)) no
      return if pre.isEmpty then branch else .block (pre ++ [branch])
    | "WhileStmt", [test, body] =>
      return .loop (← read test) (withScope (← sub body)) .skip true
    | "DoStmt", [body, test] =>
      return .loop (← read test) (withScope (← sub body)) .skip false
    | "ForStmt", [init, condDecl, test, incr, body] =>
      unless (kind condDecl).isEmpty do s.reject condDecl "for condition declaration"
      let pre ← if (kind init).isEmpty then pure .skip else sub init
      let cond ← if (kind test).isEmpty then
          pure (.lit ⟨.bool, .prvalue, s.loc j⟩ 1)
        else read test
      let next ← if (kind incr).isEmpty then pure .skip else sub incr
      return .block [pre, .loop cond (withScope (← sub body)) next true]
    | _, _ =>
      if (str j "valueCategory").isEmpty then s.reject j "unsupported statement"
      return .eval (← read j)

def parameters (s : Source) (idx : Index) (j : Json) :
    Check (List Param × List Json) := do
  let xs := children j
  let ps := xs.takeWhile fun x => kind x == "ParmVarDecl"
  let params ← ps.mapM fun p => do
    checkAttributes s p
    unless (children p).isEmpty do s.reject p "parameter attributes or default argument"
    let param ← binding s idx p
    if let .record _ := param.ty then
      unless param.isRef do s.reject p "record parameter by value"
    pure param
  return (params, xs.drop ps.length)

def resultType (s : Source) (idx : Index) (j : Json) : Check Ty := do
  let ret := ((qual j).splitOn "(").headD ""
  let ty ← readTy s idx j 32 (removeRef ret)
  if let .record _ := ty then
    unless ret.endsWith "&" do s.reject j "record return by value"
  return ty

/-- Clang writes simple exception specifications, including the implicit
    specification of a destructor, in the function type. Do not guess when
    only an unevaluated expression is available. -/
def nonThrowing (s : Source) (j : Json) : Check Bool := do
  let sig := qual j
  if sig.endsWith " noexcept" || sig.endsWith " noexcept(true)" ||
      sig.endsWith " noexcept(1)" || sig.endsWith " throw()" then return true
  if sig.endsWith " noexcept(false)" || sig.endsWith " noexcept(0)" then return false
  if sig.contains " noexcept(" || sig.contains " throw(" then
    s.reject j "computed exception specification"
  return false

def readFunction (s : Source) (idx : Index) (j : Json) : Check (Option Func) := do
  let name := str j "mangledName"
  if flag j "variadic" || name.isEmpty then s.reject j "unsupported function signature"
  let (params, rest) ← parameters s idx j
  if name == "main" && !params.isEmpty then s.reject j "main with parameters"
  let result ← resultType s idx j
  let spec ← nonThrowing s j
  match rest with
  | [] => return none
  | [body] =>
    unless kind body == "CompoundStmt" do s.reject body "unsupported function body"
    return some ⟨name, params, result, ← stmt s idx 512 body, spec⟩
  | _ => s.reject j "unsupported function definition"

end Theseus.Frontend
