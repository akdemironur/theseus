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
  return fields.filterMap fun f => inits.lookup f.id

private def method (s : Source) (idx : Index) (owner : String) (fields : List Param)
    (defaults : Defaults) (j : Json) : Check Func := do
  let name := str j "mangledName"
  if flag j "variadic" || name.isEmpty ||
      str j "storageClass" == "static" || (str j "name").startsWith "operator" then
    s.reject j "unsupported class function"
  let (params, rest) ← parameters s idx j
  let result ← resultType s idx j
  let inits := rest.takeWhile fun x => kind x == "CXXCtorInitializer"
  let [body] := rest.drop inits.length | s.reject j "expected an inline member definition"
  unless kind body == "CompoundStmt" do s.reject body "unsupported member body"
  let pre ← initializers s idx j fields defaults inits
  let code ← stmt s idx 512 body
  return ⟨name, receiver owner :: params, result, .seq (pre ++ [code]), ← nonThrowing s j⟩

private def zeroField (f : Param) (loc : String) : Stmt :=
  let i : Info := ⟨f.ty, .prvalue, loc⟩
  match f.ty with
  | .array .. => .fieldInit f (arrayFill loc none f.ty)
  | _ => .fieldInit f (.lit i 0)

/-- For a non-user-provided default constructor, value initialization first
    zero-initializes the non-reference fields. Plain default initialization
    leaves fields without an initializer indeterminate. -/
private def defaultCtor (owner : String) (fields : List Param) (defaults : Defaults)
    (loc : String) (zero : Bool) : Func :=
  let pre := if zero then (fields.filter (!·.isRef)).map (zeroField · loc) else []
  let init := fields.filterMap fun f => (defaults.lookup f.id).map (.fieldInit f)
  ⟨defaultName owner zero, [receiver owner], .void, .seq (pre ++ init), false⟩

/-- A synthetic constructor receives the explicitly provided prefix in list
    order. Omitted fields in the suffix use their default or a zero value. -/
private def aggregate (owner : String) (fields : List Param) (defaults : Defaults)
    (loc : String) (count : Option Nat) : Func :=
  let n := count.getD fields.length
  let params := (fields.take n).map fun f => {f with id := "arg." ++ f.id}
  let init := (fields.zip params).map fun (f, p) =>
    let v := Expr.var ⟨p.ty, .lvalue, loc⟩ p.id
    let x := if p.isRef then v else Expr.cast ⟨p.ty, .prvalue, loc⟩ "LValueToRValue" v
    Stmt.fieldInit f x
  let tail := (fields.drop n).map fun f =>
    match defaults.lookup f.id with
    | some x => Stmt.fieldInit f x
    | none => zeroField f loc
  ⟨aggregateName owner count, receiver owner :: params, .void, .seq (init ++ tail), false⟩

/-- A nested aggregate initializes the explicit prefix in the caller, directly
    attaching each constructed object. The suffix is evaluated on the destination,
    with no synthetic record-valued parameters or copy. -/
private def aggregateTail (s : Source) (idx : Index) (owner : String)
    (fields : List Param) (defaults : Defaults) (n : Nat) (xs : List Json) : Check Func := do
  let mut code := []
  unless (fields.drop n).length == xs.length do
    throw s!"{s.path}:1:1: unexpected aggregate suffix for {owner}"
  for (f, x) in (fields.drop n).zip xs do
    let value ← if kind x == "CXXDefaultInitExpr" then do
        let some e := defaults.lookup f.id | s.reject x "missing default member initializer"
        pure e
      else fieldValue s idx f x
    code := Stmt.fieldInit f value :: code
  return ⟨aggregateName owner (some n), [receiver owner], .void, .seq code.reverse, false⟩

def readRecord (s : Source) (idx : Index) (r : Json) : Check (Record × List Func) := do
  let name := str r "name"
  if name.isEmpty || str r "tagUsed" == "union" then
    s.reject r "anonymous record or union"
  let some cls := idx.classes.lookup name | s.reject r "missing class information"
  let members := (children r).filter fun m => !flag m "isImplicit"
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
      if flag m "explicitlyDeleted" then continue
      if kind m == "CXXMethodDecl" && flag m "pure" then continue
      if str m "explicitlyDefaulted" == "default" then
        -- A defaulted destructor can still explicitly require noexcept
        -- around teardown of a potentially throwing member.
        unless kind m == "CXXDestructorDecl" &&
            (children m).any (fun x => kind x == "CompoundStmt") do continue
      let f ← method s idx name fields defaults m
      if kind m == "CXXDestructorDecl" then dtor := some f.name
      funcs := f :: funcs
    | _ => s.reject m "unsupported class member"
  let nested := idx.nested.contains name
  if idx.directAggregate name then
    -- Even a defaulted outer copy or move can call a user-defined inner
    -- constructor. Clang's generated body records the selected overload.
    for m in children r do
      if kind m == "CXXConstructorDecl" &&
          (flag m "isImplicit" || str m "explicitlyDefaulted" == "default") &&
          generatedBody idx.nested idx.arrayOwners name m then
        funcs := (← method s idx name fields defaults m) :: funcs
  if !nested && !defaults.isEmpty then
    let selected := (children r).find? fun m =>
      kind m == "CXXConstructorDecl" && str m "explicitlyDefaulted" == "default" &&
        !(children m).any (fun x => kind x == "ParmVarDecl")
    let spec ← match selected with
      | some m => nonThrowing s m
      | none => pure false
    for zero in [false, true] do
      let f := defaultCtor name fields defaults (s.loc r) zero
      funcs := {f with nonThrowing := spec} :: funcs
  if flag (field r "definitionData") "isAggregate" then
    unless idx.directAggregate name do funcs := aggregate name fields defaults (s.loc r) none :: funcs
    for (f, n) in fields.zipIdx do
      if (defaults.lookup f.id).isSome then
        if idx.directAggregate name then
          if let some xs := idx.tails.lookup (name, n) then
            funcs := (← aggregateTail s idx name fields defaults n xs) :: funcs
        else funcs := aggregate name fields defaults (s.loc r) (some n) :: funcs
  return ({name, fields, dtor, virtuals := cls.virtuals, virtualDtor := cls.virtualDtor}, funcs)

end Theseus.Frontend
