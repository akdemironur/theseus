import Theseus.Frontend.Statements

namespace Theseus.Frontend
open Lean (Json)

private def receiver (owner : String) : Param := ⟨"this", .ptr (.record owner), false⟩

private abbrev Defaults := List (String × Expr)

/-- A move of an array can still select a const-reference copy constructor.
    In that case Clang wraps the indexed xvalue in a qualification conversion. -/
private def checkCopyIndex (s : Source) (shared arg : Json) : Check Unit := do
  let item ← if kind arg == "ImplicitCastExpr" && str arg "castKind" == "NoOp" then do
      let [x] := children arg | s.reject arg "invalid array element qualification"
      pure x
    else pure arg
  let [decay, k] := children item | s.reject item "expected an indexed array element"
  let [alias] := children decay | s.reject decay "missing array copy source"
  unless kind item == "ArraySubscriptExpr" && kind k == "ArrayInitIndexExpr" &&
      kind decay == "ImplicitCastExpr" && str decay "castKind" == "ArrayToPointerDecay" &&
      kind alias == "OpaqueValueExpr" && str alias "id" == str shared "id" do
    s.reject item "expected the shared array source at the current copy index"

/-- The shared source of each inner loop is the row selected by the
    enclosing loop's index. Check every such edge before extracting the
    leaf load or constructor. Each dimension contributes one loop node. -/
private def copyLeaf (s : Source) (idx : Index) (shared body : Json) :
    Ty → Check (Info × Option String)
  | .array t n => do
    let [row, next] := children body | s.reject body "expected a nested array copy loop"
    let [item] := children row | s.reject row "missing shared row source"
    unless kind body == "ArrayInitLoopExpr" && kind row == "OpaqueValueExpr" &&
        !(str row "id").isEmpty && (← info s idx body).ty == .array t n do
      s.reject body "inconsistent nested array copy"
    checkCopyIndex s shared item
    copyLeaf s idx row next t
  | elem => do
    let i ← info s idx body
    unless i.ty == elem && i.cat == .prvalue do s.reject body "inconsistent array copy element type"
    let [arg] := children body | s.reject body "expected one array element copy operand"
    checkCopyIndex s shared arg
    match elem with
    | .record _ =>
      unless kind body == "CXXConstructExpr" do s.reject body "expected an element constructor"
      return (i, some (← constructorName s idx i body))
    | _ =>
      unless kind body == "ImplicitCastExpr" && str body "castKind" == "LValueToRValue" do
        s.reject body "expected a scalar array element load"
      return (i, none)

/-- Check the two forms of Clang's generated ArrayInitLoopExpr. The shared
    source is evaluated once. The machine loads one scalar or invokes the
    selected element constructor at each index, consuming fuel as it goes. -/
private def copyArray (s : Source) (idx : Index) (f : Param) (x : Json) : Check Stmt := do
  let .array elem _ := f.ty | s.reject x "expected an array member"
  let [shared, body] := children x | s.reject x "expected an array copy source and body"
  let [source] := children shared | s.reject x "missing shared array copy source"
  let [object] := children source | s.reject x "expected array member access"
  let param ← if kind object == "CXXStaticCastExpr" && str object "castKind" == "NoOp" then do
      let [p] := children object | s.reject x "invalid array move source"
      pure p
    else pure object
  unless kind shared == "OpaqueValueExpr" && !(str shared "id").isEmpty &&
      kind source == "MemberExpr" && !flag source "isArrow" &&
      str source "referencedMemberDecl" == f.id && kind param == "DeclRefExpr" &&
      kind (field param "referencedDecl") == "ParmVarDecl" do
    s.reject x "expected array member of a copy or move constructor parameter"
  let cat ← match str source "valueCategory" with
    | "lvalue" => pure Cat.lvalue
    | "xvalue" => pure Cat.xvalue
    | _ => s.reject source "expected a glvalue array source"
  let base := Expr.member ⟨f.ty, cat, s.loc source⟩ (← exprAt s idx 512 object) f.id
  unless (← info s idx x).ty == f.ty do s.reject x "inconsistent array copy types"
  let (i, ctor) ← copyLeaf s idx shared body elem
  return .arrayCopy i f base ctor

private def fieldValue (s : Source) (idx : Index) (f : Param) (x : Json) : Check Expr := do
  let direct := match f.ty with | .record _ => !f.isRef | _ => false
  fullExpr s idx x direct

/-- Default initialization of an omitted scalar member starts its lifetime
    without changing its stored value. The same applies to every scalar
    leaf of an omitted array. Class subobjects use a selected constructor. -/
private def defaultField (loc : String) (f : Param) : Option Stmt :=
  if f.isRef then none else
  match f.ty.arrayShape.1 with
  | .record _ => none
  | _ => some (.fieldDefault ⟨f.ty, .prvalue, loc⟩ f)

/-- Every explicit initializer of a field runs in the context
    of the new object. Match it by ID, then emit statements in declaration order. -/
private def initializers (s : Source) (idx : Index) (ctor : Json)
    (fields : List Param) (defaults : Defaults) (xs : List Json) : Check (List Stmt) := do
  let mut inits := []
  for init in xs do
    let target := field init "anyInit"
    let [x] := children init | s.reject ctor "unexpected field initializer"
    let base := field init "baseInit"
    let id ← if !base.isNull then do
        let n := (field base "desugaredQualType").getStr?.toOption.getD (str base "qualType")
        let direct := fields.any (·.id == baseId n false)
        let shared := fields.any (·.id == baseId n true)
        if direct && shared then
          unless ["virtual base", "non-virtual base"].contains (str x "constructionKind") do
            s.reject ctor "ambiguous base initializer"
          pure (baseId n (str x "constructionKind" == "virtual base"))
        else pure (baseId n shared)
      else do
        unless kind target == "FieldDecl" do s.reject ctor "delegating constructor initializer"
        pure (str target "id")
    let some f := fields.find? (·.id == id)
      | s.reject ctor "unresolved member or base initializer"
    let code ← if kind x == "ArrayInitLoopExpr" then copyArray s idx f x
      else if kind x == "CXXDefaultInitExpr" then do
        let some e := defaults.lookup id | s.reject ctor "missing default member initializer"
        pure (Stmt.fieldInit f e)
      else pure (Stmt.fieldInit f (← fieldValue s idx f x))
    inits := (id, code) :: inits
  let loc := s.loc ctor
  return fields.filterMap fun f => inits.lookup f.id <|> defaultField loc f

private def method (s : Source) (idx : Index) (owner : String) (fields : List Param)
    (defaults : Defaults) (j : Json) : Check Func := do
  let name := str j "mangledName"
  let op := str j "name"
  let argc := ((children j).filter (fun p => kind p == "ParmVarDecl")).length
  if flag j "variadic" || name.isEmpty || str j "storageClass" == "static" ||
      (op.startsWith "operator" && !(idx.linkedHeader && linkedOperator op argc &&
        !idx.classes.any (fun (_, c) => c.virtuals.any (·.2 == name)))) then
    s.reject j "unsupported class function"
  let (params, rest) ← parameters s idx j
  let result ← resultType s idx j
  let inits := rest.takeWhile fun x => kind x == "CXXCtorInitializer"
  let pre ← if kind j == "CXXConstructorDecl" then initializers s idx j fields defaults inits
    else pure []
  let code ← match rest.drop inits.length with
    | [body] => do
      unless kind body == "CompoundStmt" do s.reject body "unsupported member body"
      stmt s idx 512 body
    | [] =>
      -- A used defaulted destructor has an empty body even when the dump
      -- omits it. The machine separately destroys its member subobjects.
      if kind j == "CXXDestructorDecl" && str j "explicitlyDefaulted" == "default" &&
          flag j "isUsed" then pure (.block [])
      else s.reject j "expected an inline member definition"
    | _ => s.reject j "expected an inline member definition"
  return ⟨name, receiver owner :: params, result, .seq (pre ++ [code]), ← nonThrowing s idx j⟩

/-- Value initialization can request preliminary zeroing at the call site.
    Both forms execute this same pass in member declaration order. -/
private def defaultCtor (owner : String) (fields : List Param) (defaults : Defaults)
    (loc : String) : Func :=
  let init := fields.filterMap fun f =>
    (defaults.lookup f.id).map (.fieldInit f) <|> defaultField loc f
  ⟨defaultName owner, [receiver owner], .void, .seq init, false⟩

/-- Omitted aggregate elements run with the new receiver in the enclosing
    full-expression. A function call here would retire temporaries early. -/
private def aggregateTail (s : Source) (idx : Index) (owner : String)
    (fields : List Param) (defaults : Defaults) (n : Nat) (xs : List Json) :
    Check (List (Param × Expr)) := do
  let mut code := []
  unless (fields.drop n).length == xs.length do
    throw s!"{s.path}:1:1: unexpected aggregate suffix for {owner}"
  for (f, x) in (fields.drop n).zip xs do
    let value ← if kind x == "CXXDefaultInitExpr" then do
        let some e := defaults.lookup f.id | s.reject x "missing default member initializer"
        pure e
      else fieldValue s idx f x
    code := (f, aggregateElement value) :: code
  return code.reverse

def readRecord (s : Source) (idx : Index) (r : Json) : Check (Record × List Func) := do
  let name := str r "name"
  let aliases := Aliases.forRecord r
  if aliases.any (fun (a, _) => !a.contains "<" && idx.records.contains a) then
    s.reject r "class alias shadows a global record"
  let idx := {idx with aliases := aliases ++ idx.aliases}
  if name.isEmpty || str r "tagUsed" == "union" then
    s.reject r "anonymous record or union"
  let some cls := idx.classes.lookup name | s.reject r "missing class information"
  -- [class.dtor]/8. A non-trivial member gives its owner a non-trivial
  -- destructor even if the source never spells one. Keep Clang's name
  -- and resolved exception specification for the implicit call.
  let members := (children r).filter fun m => !flag m "isImplicit" ||
    (kind m == "CXXDestructorDecl" && flag m "isUsed" && str m "explicitlyDefaulted" == "default")
  -- The supported target places a single trailing, trivial empty
  -- no_unique_address member at byte zero among scalar data members.
  -- Retain its marked identity for layout, construction and teardown.
  let overlap := members.filter (fun m => kind m == "FieldDecl" && (str m "id").startsWith "overlap:")
  if !overlap.isEmpty then
    let [m] := overlap | s.reject r "multiple overlapping members"
    let [a] := children m | s.reject m "expected an uninitialized empty class member"
    let .record owner := (← binding s idx m).ty | s.reject m "expected an overlapping class member"
    let fields := members.filter (fun f => kind f == "FieldDecl")
    unless idx.linkedHeader && kind a == "NoUniqueAddressAttr" && !flag m "hasInClassInitializer" &&
        !flag m "mutable" && !(← binding s idx m).isRef &&
        idx.emptyClasses.contains owner && flag (field r "definitionData") "isStandardLayout" &&
        (field r "bases").isNull && (fields.getLast?.map (str · "id")) == some (str m "id") &&
        fields.length ≥ 2 do
      s.reject m "expected one trailing trivial empty class member"
    for f in fields.dropLast do
      let p ← binding s idx f
      if p.isRef then s.reject f "expected scalar peers of an overlapping member"
      match p.ty with
      | .record _ | .array .. | .void => s.reject f "expected scalar peers of an overlapping member"
      | _ => pure ()
  let members := members.map fun m =>
    if kind m == "FieldDecl" && (str m "id").startsWith "overlap:" then m.setObjVal! "inner" (.arr #[])
    else m
  for m in members do checkAttributes s m
  let fieldDecls := members.filter fun m => kind m == "FieldDecl"
  let fields ← fieldDecls.mapM fun m => do
    if flag m "isBitfield" || (children m).length != (flag m "hasInClassInitializer").toNat ||
        (str m "name").isEmpty then
      s.reject m "bit-field, attribute or unnamed field"
    let f ← binding s idx m
    match f.ty with
    | .array _ 0 | .void => s.reject m "unsupported array or void field"
    | _ => pure f
  let mut defaults : Defaults := []
  for (f, m) in fields.zip fieldDecls do
    if let [x] := children m then defaults := (f.id, ← fieldValue s idx f x) :: defaults
  let fields := cls.slots ++ fields
  let mut dtor := none
  let mut funcs := []
  for m in members do
    match kind m with
    | "FieldDecl" | "AccessSpecDecl" => continue
    | "CXXConstructorDecl" | "CXXDestructorDecl" | "CXXMethodDecl" =>
      if deletedMember m then continue
      if kind m == "CXXMethodDecl" && flag m "pure" then continue
      if str m "explicitlyDefaulted" == "default" then
        -- A defaulted destructor can still explicitly require noexcept
        -- around teardown of a potentially throwing member.
        -- A trivial defaulted destructor has no implicit replacement
        -- obligation under [basic.life]/9, even if Clang emits a body.
        unless kind m == "CXXDestructorDecl" && flag (field (field r "definitionData") "dtor") "nonTrivial" &&
            (flag m "isUsed" || (children m).any (fun x => kind x == "CompoundStmt")) do continue
      let f ← method s idx name fields defaults m
      if kind m == "CXXDestructorDecl" then dtor := some f.name
      funcs := f :: funcs
    | _ => s.reject m "unsupported class member"
  let nested := idx.nested.contains name
  if nested || idx.arrayOwners.contains name then
    -- Even a defaulted outer copy or move can call a user-defined inner
    -- constructor. Clang's generated body records the selected overload.
    for m in children r do
      if kind m == "CXXConstructorDecl" && !deletedMember m &&
          (flag m "isImplicit" || str m "explicitlyDefaulted" == "default") &&
          generatedBody idx.nested idx.arrayOwners name m then
        funcs := (← method s idx name fields defaults m) :: funcs
  if !nested && !defaults.isEmpty then
    -- Member defaults can coexist with a deleted zero-argument constructor.
    -- Only an available generated constructor needs a synthetic body.
    let selected := (children r).find? fun m =>
      kind m == "CXXConstructorDecl" && !deletedMember m &&
        (flag m "isImplicit" || str m "explicitlyDefaulted" == "default") &&
        !(children m).any (fun x => kind x == "ParmVarDecl")
    if let some m := selected then
      let f := defaultCtor name fields defaults (s.loc r)
      funcs := {f with nonThrowing := ← nonThrowing s idx m} :: funcs
  let mut aggregateTails := []
  if flag (field r "definitionData") "isAggregate" then
    for (f, n) in fields.zipIdx do
      if (defaults.lookup f.id).isSome then
        for form in [AggregateForm.braces, .parens] do
          if let some xs := idx.tails.lookup (name, form, n) then
            let tail ← aggregateTail s idx name fields defaults n xs
            aggregateTails := ((form, n), tail) :: aggregateTails
  return ({name, fields, dtor, virtuals := cls.virtuals, virtualDtor := cls.virtualDtor, aggregateTails}, funcs)

end Theseus.Frontend
