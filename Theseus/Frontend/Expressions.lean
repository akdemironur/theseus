import Theseus.Frontend.Types

namespace Theseus.Frontend
open Lean (Json)

private def assignmentOps := ["=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^="]
private def arithmeticOps := ["+", "-", "*", "/", "%", "&", "|", "^", "==", "!=", "<", ">", "<=", ">="]
private def sequencedOps := [",", "&&", "||", "<<", ">>"]

private def filler (j : Json) := ((field j "array_filler").getArr?.toOption.getD #[]).toList

/-- Conservatively approximate memory accesses in an operand, including those
    in argument expressions. Function body execution is indeterminately sequenced
    with other evaluations under [intro.execution]. -/
private def accesses : Nat → Json → Bool × Bool
  | 0, _ => (true, true)
  | n + 1, j =>
    let op := str j "opcode"
    let reads := str j "castKind" == "LValueToRValue"
    let writes := assignmentOps.contains op || op == "++" || op == "--" ||
      kind j == "CXXDeleteExpr"
    (children j ++ filler j).foldl (fun (r,w) c =>
      let (cr,cw) := accesses n c
      (r || cr, w || cw)) (reads, writes)

/-- Avoid resolving a declaration's own initializer to a previous activation in
    a recursive call. This subset binds a local *after* evaluating its initializer. -/
def usesDecl (id : String) : Nat → Json → Bool
  | 0, _ => true
  | n + 1, j =>
    str (field j "referencedDecl") "id" == id ||
    (children j ++ filler j).any (usesDecl id n)

private def checkBinary (s : Source) (idx : Index) (i : Info) (j x y : Json) :
    Check String := do
  let op := str j "opcode"
  if kind j == "CompoundAssignOperator" then
    for key in ["computeLHSType", "computeResultType"] do
      let t ← readTy s idx j 32 (str (field j key) "qualType")
      unless t == i.ty do s.reject j "compound assignment with promoted left operand"
  if arithmeticOps.contains op then
    let (rx, wx) := accesses 512 x
    let (ry, wy) := accesses 512 y
    if (wx && (ry || wy)) || (wy && rx) then
      s.reject j "potentially conflicting unsequenced accesses"
  else unless assignmentOps.contains op || sequencedOps.contains op do
    s.reject j s!"unsupported binary operator '{op}'"
  return op

private def arrayItems (s : Source) (j : Json) : Check (List Json) := do
  -- Clang emits a filler followed by the explicit initializers *instead*
  -- of an inner array when some elements need implicit initialization.
  match filler j with
  | [] => return children j
  | zero :: items =>
    unless kind zero == "ImplicitValueInitExpr" && (children j).isEmpty do
      s.reject j "unsupported array filler"
    return items

private def allowedCasts := ["LValueToRValue", "IntegralCast", "IntegralToBoolean",
  "NoOp", "ToVoid", "ArrayToPointerDecay", "PointerToBoolean", "NullToPointer",
  "PointerToIntegral", "IntegralToPointer"]

private def memberBase (s : Source) (j : Json) (base : Expr) : Check Expr := do
  unless flag j "isArrow" do return base
  let .ptr ty := base.info.ty | s.reject j "expected a pointer to a record"
  return .unary ⟨ty, .lvalue, s.loc j⟩ "*" false base

private def constructorName (s : Source) (idx : Index) (i : Info) (j : Json) : Check String := do
  let .record owner := i.ty | s.reject j "expected record construction"
  let sig := str (field j "ctorType") "qualType"
  let some name := idx.constructors.lookup (owner, sig)
    | s.reject j s!"cannot resolve constructor '{owner}' of type '{sig}'"
  unless str j "constructionKind" == "complete" do s.reject j "subobject construction"
  if name.isEmpty && (children j).isEmpty && idx.withDefaults.contains owner then
    return defaultName owner (flag j "zeroing")
  if flag j "zeroing" then
    unless name.isEmpty && (children j).isEmpty do
      s.reject j "zero-initialization before nontrivial construction"
    return "zero"
  return if flag j "list" && !name.isEmpty then "{}" ++ name else name

def exprAt (s : Source) (idx : Index) : Nat → Json → Check Expr
  | 0, j => s.reject j "expression nesting limit"
  | depth + 1, j => do
    let i ← info s idx j
    let sub := exprAt s idx depth
    match kind j, children j with
    | "IntegerLiteral", [] =>
      let some n := (str j "value").toInt? | s.reject j "invalid integer literal"
      return .lit i n
    | "CXXBoolLiteralExpr", [] => return .lit i (if flag j "value" then 1 else 0)
    | "CXXNullPtrLiteralExpr", [] => return .lit i 0
    | "DeclRefExpr", [] =>
      let decl := field j "referencedDecl"
      unless ["VarDecl", "ParmVarDecl"].contains (kind decl) do
        s.reject j "unsupported declaration reference"
      return .var i (str decl "id")
    | "ParenExpr", [x] => sub x
    | "ImplicitCastExpr", [x] | "CXXStaticCastExpr", [x] | "CStyleCastExpr", [x]
    | "CXXReinterpretCastExpr", [x] | "CXXFunctionalCastExpr", [x] =>
      let k := str j "castKind"
      if k == "ConstructorConversion" then return ← sub x
      if k == "PointerToIntegral" && (qual x).contains "const" then
        s.reject j "integer token for pointer to const"
      if kind j == "CStyleCastExpr" && k == "NoOp" && (qual x).contains "const" &&
          (i.cat != .prvalue || (qual j).contains "*") then
        s.reject j "C-style cast of const object"
      unless allowedCasts.contains k do s.reject j s!"unsupported cast '{k}'"
      return .cast i k (← sub x)
    | "UnaryOperator", [x] =>
      let op := str j "opcode"
      unless ["+", "-", "!", "~", "++", "--", "&", "*"].contains op do
        s.reject j s!"unsupported unary operator '{op}'"
      return .unary i op (flag j "isPostfix") (← sub x)
    | "BinaryOperator", [x, y] | "CompoundAssignOperator", [x, y] =>
      return .binary i (← checkBinary s idx i j x y) (← sub x) (← sub y)
    | "ConditionalOperator", [c, x, y] => return .cond i (← sub c) (← sub x) (← sub y)
    | "CallExpr", f :: args =>
      return .call i (← callee s idx depth f) (← args.mapM sub)
    | "CXXThisExpr", [] =>
      return .cast i "LValueToRValue" (.var {i with cat := .lvalue} "this")
    | "MemberExpr", [x] =>
      return .member i (← memberBase s j (← sub x)) (str j "referencedMemberDecl")
    | "CXXMemberCallExpr", f :: args =>
      let [x] := children f | s.reject j "expected a direct method call"
      let some fn := idx.methods.lookup (str f "referencedMemberDecl")
        | s.reject j "unresolved member function"
      let base ← memberBase s f (← sub x)
      let ptr := Expr.unary ⟨.ptr base.info.ty, .prvalue, s.loc f⟩ "&" false base
      return .call i fn (ptr :: (← args.mapM sub))
    | "CXXConstructExpr", args | "CXXTemporaryObjectExpr", args =>
      return .construct i (← constructorName s idx i j) (← args.mapM sub)
    | "ExprWithCleanups", [x] => return .cleanup i (← sub x)
    | "MaterializeTemporaryExpr", [x] =>
      let duration := str j "storageDuration"
      let owner := str (field j "extendingDecl") "id"
      unless duration == "full expression" ||
          (duration == "automatic" && idx.extending == some owner) do
        s.reject j "unsupported extension of temporary lifetime"
      return .cast i (kind j) (← sub x)
    | "CXXBindTemporaryExpr", [x] => return .cast i (kind j) (← sub x)
    | "ArraySubscriptExpr", [a, b] => return .binary i "[]" (← sub a) (← sub b)
    | "InitListExpr", xs =>
      if let .record name := i.ty then
        -- Omitted members can refer to an earlier field of the new object,
        -- so evaluate the defaulted suffix inside the generated constructor.
        let args := xs.takeWhile fun x => kind x != "CXXDefaultInitExpr"
        let tail := xs.drop args.length
        unless tail.all (fun x => ["CXXDefaultInitExpr", "ImplicitValueInitExpr"].contains (kind x)) do
          s.reject j "explicit aggregate element after a default member initializer"
        let count := if tail.isEmpty then none else some args.length
        return .construct i ("{}" ++ aggregateName name count) (← args.mapM sub)
      if let .array .. := i.ty then
        return .initList i (← (← arrayItems s j).mapM sub)
      match xs with
      | [] => return .lit i 0
      | [x] => sub x
      | _ => s.reject j "unsupported initializer list"
    | "ImplicitValueInitExpr", [] | "CXXScalarValueInitExpr", [] =>
      if let .array .. := i.ty then return .initList i []
      return .lit i 0
    | "CXXNewExpr", xs =>
      if flag j "isPlacement" then s.reject j "placement new"
      if let .ptr (.record _) := i.ty then
        if flag j "isArray" then s.reject j "dynamic arrays of records"
        let [init] := xs | s.reject j "expected a record initializer"
        let e ← sub init
        let .construct .. := e | s.reject j "expected direct record construction"
        return .newObj i none (some e)
      let (size, rest) ← if flag j "isArray" then do
          let n :: rest := xs | s.reject j "missing new[] size"
          pure (some (← sub n), rest)
        else pure (none, xs)
      let init ← match rest with
        | [] => pure none
        | [x] => do
          if size.isSome && kind x == "ImplicitValueInitExpr" && (qual x).endsWith "[]" then
            let .ptr base := i.ty | s.reject j "expected a pointer result"
            pure (some (.initList {i with ty := .array base 0} []))
          else pure (some (← sub x))
        | _ => s.reject j "unsupported new initializer"
      return .newObj i size init
    | "CXXDeleteExpr", [x] =>
      let obj ← sub x
      if let .ptr (.record _) := obj.info.ty then
        if flag j "isArray" then s.reject j "array deletion of records"
      return .deleteObj i (flag j "isArray") obj
    | _, _ => s.reject j "unsupported expression"

/-- Clang can omit ExprWithCleanups for trivially destructible class objects.
    Their storage still expires at the end of the *enclosing* full-expression.
    Never introduce this boundary while recursively translating operands. -/
private def mayMaterialize (idx : Index) : Nat → Json → Bool
  | 0, _ => true
  | n + 1, j =>
    ["CXXConstructExpr", "CXXTemporaryObjectExpr", "MaterializeTemporaryExpr"].contains (kind j) ||
    (kind j == "InitListExpr" && idx.records.contains (qual j)) ||
    (children j ++ filler j).any (mayMaterialize idx n)

def fullExpr (s : Source) (idx : Index) (j : Json) (directResult : Bool) : Check Expr := do
  let e ← exprAt s idx 512 j
  if let .cleanup .. := e then return e
  let direct := directResult &&
    ["CXXConstructExpr", "CXXTemporaryObjectExpr", "InitListExpr"].contains (kind j)
  let roots := if direct then children j else [j]
  if roots.any (mayMaterialize idx 512) then return .cleanup e.info e
  return e

def expr (s : Source) (idx : Index) (j : Json) := fullExpr s idx j false

end Theseus.Frontend
