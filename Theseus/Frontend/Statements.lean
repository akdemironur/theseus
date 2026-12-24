import Theseus.Frontend.Publication

namespace Theseus.Frontend
open Lean (Json)

private def hasCall : Nat → Json → Bool
  | 0, _ => true
  | n + 1, j =>
    ["CallExpr", "CXXMemberCallExpr", "CXXConstructExpr", "CXXTemporaryObjectExpr"].contains
      (kind j) || (children j ++ filler j).any (hasCall n)

private def splitCleanup (j : Json) : Json × Bool :=
  match kind j, children j with
  | "ExprWithCleanups", [x] => (x, true)
  | _, _ => (j, false)

/-- The store precedes destruction of full-expression temporaries. Clang
    can attach that cleanup to the whole assignment or initializer list. -/
private def unionValue (s : Source) (idx : Index) (f : Param) (x : Json)
    (cleanup : Bool) : Check Expr := do
  let e ← fullExpr s idx x false
  unless e.info.ty == f.ty do s.reject x "union initializer type mismatch"
  if let .cleanup .. := e then return e
  return if cleanup then .cleanup e.info e else e

/-- [dcl.init.aggr]/5. Without a default member initializer, empty braces
    select the first field. Default initialization selects no field at all. -/
private def unionLocal (s : Source) (idx : Index) (j : Json) (fields : List Param) :
    Check Stmt := do
  let p : Param := ⟨str j "id", .record (unionSpelling j), false⟩
  let i : Info := ⟨p.ty, .prvalue, s.loc j⟩
  let error := "union requires default or single-field list initialization"
  let [outer] := children j | s.reject j error
  let (init, cleanup) := splitCleanup outer
  match kind init, children init with
  | "CXXConstructExpr", [] =>
    unless str j "init" == "call" && !flag init "zeroing" && !cleanup &&
        str init "constructionKind" == "complete" do s.reject init error
    return .unionDecl i p fields none
  | "InitListExpr", xs =>
    let selected := field init "field"
    let some f := fields.find? (·.id == str selected "id") | s.reject init error
    let value ← match xs with
      | [] => do
        unless fields.head?.any (·.id == f.id) && !cleanup do s.reject init error
        pure (Expr.lit ⟨f.ty, .prvalue, s.loc init⟩ 0)
      | [x] => unionValue s idx f x cleanup
      | _ => s.reject init error
    return .unionDecl i p fields (some (f.id, value))
  | _, _ => s.reject init error

/-- [class.union]/6. Only a direct assignment in discarded statement
    position may activate a variant. Never give an alias that authority. -/
private def unionAssignment? (s : Source) (idx : Index) (j : Json) : Check (Option Stmt) := do
  let (assign, cleanup) := splitCleanup j
  unless kind assign == "BinaryOperator" && str assign "opcode" == "=" do return none
  let [lhs, rhs] := children assign | return none
  let some u ← unionAccess? s idx lhs | return none
  -- [expr.ass]/7. For a mixed union we cannot establish that an
  -- overlapping source uses the destination type. Decline all self-uses.
  if u.mixed && usesDecl u.owner 513 rhs then
    s.reject rhs "possible overlapping assignment between union members of different types"
  let e ← unionValue s idx u.member rhs cleanup
  return some (.unionAssign (← info s idx assign) u.owner u.member.id e)

private def localDecl (s : Source) (idx : Index) (j : Json) : Check Stmt := do
  checkAttributes s j
  if kind j == "StaticAssertDecl" then return .skip
  if kind j == "TypeAliasDecl" || kind j == "TypedefDecl" then
    if (idx.aliases.lookup (str j "name")).isSome then
      s.reject j "local declaration shadows a class alias"
    let _ ← readTy s idx j 32 (qual j)
    return .skip
  unless kind j == "VarDecl" do s.reject j "unsupported declaration"
  unless (str j "storageClass").isEmpty && (str j "tls").isEmpty do
    s.reject j "non-automatic local"
  if let some fields := idx.unions.lookup (unionSpelling j) then
    return ← unionLocal s idx j fields
  let p ← binding s idx j
  let ordinary := !p.isRef && !flag j "constexpr" && (stdArraySize idx (qual j)).isNone
  if ordinary && (children j).isEmpty then
    let i : Info := ⟨p.ty, .prvalue, s.loc j⟩
    if let .record _ := p.ty.arrayShape.1 then s.reject j "missing class initializer"
    if let .array (.array ..) _ := p.ty then
      -- The automatic array and its rows exist, but no scalar stores occur.
      return .arrayDecl p (.recordArray i [] none)
    return .uninit i p
  let [init] := children j | s.reject j "expected one initializer for a local variable"
  -- A braced aggregate can extend a separate temporary for each
  -- reference member, including members of different array elements.
  -- The result path can recover missing annotations for a braced prvalue.
  let idx := match p.ty.arrayShape.1 with
    | .record _ => if ordinary then {idx with extending := some p.id} else idx
    | _ => idx
  let site := if idx.extending == some p.id then some Binding.Site.result else none
  let selfRef := usesDecl p.id 513 init
  let integral := [Ty.uchar, .int, .long, .uint, .ulong, .bool].contains p.ty
  let numeric := !p.isRef && (integral || p.ty == .float32 || p.ty == .float64)
  if selfRef && !ordinary && !numeric then s.reject j "self-reference in local initializer"
  if let .array .. := p.ty then
    if ordinary then
      -- All built-in arrays are initialized element by element in their
      -- destination. Only a use of this array can need its completed bound.
      let idx := if selfRef then {idx with initializingArray := some p} else idx
      return .arrayDecl p (← fullExpr s idx init false site)
  let constInt := integral && (qual j).contains "const" && !p.isRef
  if flag j "constexpr" || (constInt && idx.constantUses.contains p.id) then
    unless numeric do
      s.reject j "constexpr local requires a numeric scalar"
    return .constDecl p (← expr s idx init)
  -- A reference or const integral local can undergo trial constant evaluation.
  -- The JSON does not label the result of a trial on the VarDecl itself.
  if (constInt || p.isRef) && idx.testsConstant && hasCall 512 init then
    s.reject j "ambiguous trial constant evaluation of local initializer"
  if p.isRef then
    -- [class.temporary]/6.7–8. One arm may be an existing glvalue.
    -- Only an evaluated materialization can mark storage for transfer.
    return .decl p (← fullExpr s {idx with extending := some p.id} init false (some .reference))
  let direct := match p.ty with | .record _ => !p.isRef | _ => false
  let e ← fullExpr s idx init direct site
  if direct && selfRef then
    let result := match e with | .cleanup _ x => x | x => x
    unless result.info.ty == p.ty && directConstruction result do
      s.reject init "expected direct construction of the named local"
  return .decl p e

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
  match p.ty with
  | .record name =>
    unless p.isRef && [name ++ " &", "const " ++ name ++ " &"].contains (qual decl) &&
        (children decl).isEmpty do
      s.reject decl "expected an exact class lvalue reference handler"
    checkExceptionClass s idx decl name
  | _ =>
    unless p.ty == .int && !(qual decl).endsWith "&&" do
      s.reject decl "expected an int or int& catch parameter"
  -- Even catch(int) has a declaration identity in Clang's dump.
  let id := if p.id.isEmpty then "catch." ++ str handler "id" else p.id
  return some {p with id}

/-- The iterator declarations and comparisons are synthesized by Clang.
    A direct range over std::array<int, N> visits the N elements in order.
    Keep the user's binding identity and whether it aliases an element. -/
private def arrayRange (s : Source) (idx : Index) (j start range element : Json) :
    Check (Param × Expr) := do
  unless (kind start).isEmpty do s.reject start "initializer in array range loop"
  let [hidden] := children range | s.reject j "expected a range declaration"
  let [base] := children hidden | s.reject j "expected a range expression"
  let arr ← stdArrayBase s idx base
  let [v] := children element | s.reject j "expected a range variable"
  checkAttributes s v
  unless kind v == "VarDecl" && (str v "storageClass").isEmpty &&
      ["int", "const int", "int &", "const int &", "value_type &", "const value_type &"].contains
        (qual v) do s.reject v "expected an int or int& range variable"
  return (⟨str v "id", .int, (qual v).endsWith "&"⟩, arr)

def stmt (s : Source) (idx : Index) : Nat → Json → Check Stmt
  | 0, j => s.reject j "statement nesting limit"
  | depth + 1, j => do
    unless (field j "fpoptions").isNull do s.reject j "nondefault floating-point options"
    let sub := stmt s idx depth
    let read := expr s idx
    match kind j, children j with
    | "CompoundStmt", xs =>
      if idx.standardHeaders then return .block (← Publication.block s sub xs)
      return .block (← xs.mapM sub)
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
    | "CXXForRangeStmt", [start, range, _, _, _, _, elem, body] =>
      let (p, arr) ← arrayRange s idx j start range elem
      return .arrayFor p arr (withScope (← sub body))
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
      if !idx.unions.isEmpty then
        if let some assign ← unionAssignment? s idx j then return assign
      return .eval (← read j)

/-- A trivial empty parameter is consumed only in a trivial copy or
    move to the corresponding empty member. No reference or address of
    the parameter can escape the call. A fresh argument prvalue supplies
    its storage, with no observable destructor. -/
private def emptyDefault (s : Source) (idx : Index) (ctor p : Json) (param : Param) :
    Check Bool := do
  let .record name := param.ty | return false
  unless idx.linkedHeader && kind ctor == "CXXConstructorDecl" && !param.isRef &&
      idx.emptyClasses.contains name && !idx.emptyTags.contains name do return false
  let [arg] := children p | return false
  unless kind arg == "CXXTemporaryObjectExpr" && (children arg).isEmpty do return false
  let .construct i "zero" [] ← exprAt s idx 512 arg | return false
  unless i.ty == param.ty && i.cat == .prvalue do return false
  let [init] := (children ctor).filter (usesDecl param.id 512) | return false
  let target := field init "anyInit"
  unless kind init == "CXXCtorInitializer" && kind target == "FieldDecl" &&
      (str target "id").startsWith "overlap:" do return false
  let [x] := children init | return false
  let .construct out "" [.cast _ "NoOp" (.var _ id)] ← exprAt s idx 512 x | return false
  return out.ty == param.ty && id == param.id

def parameters (s : Source) (idx : Index) (j : Json) :
    Check (List Param × List Json) := do
  let xs := (children j).dropWhile (fun x => kind x == "TemplateArgument")
  let ps := xs.takeWhile fun x => kind x == "ParmVarDecl"
  let params ← ps.mapM fun p => do
    checkAttributes s p
    let param ← binding s idx p
    if !(children p).isEmpty then
      unless ← emptyDefault s idx j p param do s.reject p "parameter attributes or default argument"
      return param
    if let .record name := param.ty then
      -- A fresh argument prvalue supplies the object for an unnamed tag.
      -- It has no fields, nontrivial cleanup or identity accessible to the callee.
      unless param.isRef || ((str p "name").isEmpty && idx.emptyTags.contains name) do
        s.reject p "record parameter by value"
    pure param
  return (params, xs.drop ps.length)

private def directMethodResult (idx : Index) (j : Json) (name : String) : Bool := Id.run do
  unless idx.linkedHeader && kind j == "CXXMethodDecl" && !idx.nested.contains name &&
      !idx.arrayOwners.contains name && (idx.classes.lookup name).any (·.directResult) do
    return false
  let [body] := children j | return false
  let [ret] := children body | return false
  let [ctor] := children ret | return false
  return kind body == "CompoundStmt" && kind ret == "ReturnStmt" &&
    kind ctor == "CXXTemporaryObjectExpr" && str ctor "valueCategory" == "prvalue"

def resultType (s : Source) (idx : Index) (j : Json) : Check Ty := do
  let (ret, args) := functionParts j
  if args.startsWith "(*" || args.startsWith "(&" then
    s.reject j "unsupported function result declarator"
  let (name, isRef) := splitReference (← Aliases.resolve s idx.aliases j ret.trimAscii.toString)
  let ty ← readTy s idx j 32 name
  if let .record owner := ty then
    unless isRef || directMethodResult idx j owner do s.reject j "record return by value"
  return ty

/-- Clang writes simple exception specifications, including the implicit
    specification of a destructor, in the function type. Do not guess when
    only an unevaluated expression is available. -/
def nonThrowing (s : Source) (idx : Index) (j : Json) : Check Bool := do
  let sig := (functionParts j).2
  if sig.endsWith " noexcept" || sig.endsWith " noexcept(true)" ||
      sig.endsWith " noexcept(1)" || sig.endsWith " throw()" then return true
  if sig.endsWith " noexcept(false)" || sig.endsWith " noexcept(0)" then return false
  if idx.assignmentTraits.any (fun t => sig.endsWith (" noexcept(" ++ t ++ "::value)")) then
    return true
  if sig.contains " noexcept(" || sig.contains " throw(" then
    s.reject j "computed exception specification"
  return false

/-- [dcl.init.ref]/5 and [expr.cond]/1,5. Check both possible referents.
    The translated initializer still evaluates the condition exactly once
    and binds the chosen address, which cannot be known in general here. -/
private def eligibleReferent (ids : List (String × String)) (name : String) : Nat → Json → Bool
  | 0, _ => false
  | n + 1, j =>
    match kind j, children j with
    | "ParenExpr", [x] => eligibleReferent ids name n x
    | "ConditionalOperator", [_, yes, no] =>
      str j "valueCategory" == "lvalue" && qual j == name &&
        eligibleReferent ids name n yes && eligibleReferent ids name n no
    | _, _ => (localTargetId? ids name j).isSome

private def addTarget (records : List String) (ids : List (String × String)) (d : Json) :
    List (String × String) := Id.run do
  let id := str d "id"
  unless kind d == "VarDecl" && !id.isEmpty && (str d "storageClass").isEmpty &&
      (str d "tls").isEmpty && !flag d "constexpr" && !flag d "isImplicit" do return ids
  -- Only an exact lvalue-reference spelling qualifies. In particular,
  -- do not collapse T&& or an alias for const T to an unqualified T.
  let ty := str (field d "type") "qualType"
  let isRef := ty.endsWith " &"
  let name := if isRef then (ty.dropEnd 2).toString else ty
  unless name == "int" || records.contains name do return ids
  if isRef then
    let [init] := children d | return ids
    unless eligibleReferent ids name 512 init do return ids
  return (id, name) :: ids

/-- Visit ordinary declarations in order, including multiple declarators.
    Clang resolves each name to a unique declaration ID. Skip handler and
    range bindings, and check qualifications before type erasure. -/
private def collectTargets (records : List String) :
    Nat → List (String × String) → Json → List (String × String)
  | 0, ids, _ => ids
  | n + 1, ids, j =>
    let xs := children j
    match kind j with
    | "DeclStmt" => xs.foldl (addTarget records) ids
    | "CXXForRangeStmt" => xs.getLast?.toList.foldl (collectTargets records n) ids
    | "CompoundStmt" | "IfStmt" | "ForStmt" | "WhileStmt" | "DoStmt"
    | "CXXTryStmt" | "CXXCatchStmt" => xs.foldl (collectTargets records n) ids
    | _ => ids

def readFunction (s : Source) (idx : Index) (j : Json) : Check (Option Func) := do
  let name := str j "mangledName"
  if flag j "immediate" then s.reject j "consteval function"
  if flag j "variadic" || name.isEmpty then s.reject j "unsupported function signature"
  let (params, rest) ← parameters s idx j
  if name == "main" && !params.isEmpty then s.reject j "main with parameters"
  let result ← resultType s idx j
  let spec ← nonThrowing s idx j
  match rest with
  | [] => return none
  | [body] =>
    unless kind body == "CompoundStmt" do s.reject body "unsupported function body"
    let idx := if name == "main" then
        {idx with reusableLocals := collectTargets idx.records 512 [] body}
      else idx
    return some ⟨name, params, result, ← stmt s idx 512 body, spec⟩
  | _ => s.reject j "unsupported function definition"

end Theseus.Frontend
