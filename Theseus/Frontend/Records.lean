import Theseus.Frontend.Statements

namespace Theseus.Frontend
open Lean (Json)

private def receiver (owner : String) : Param := ⟨"this", .ptr (.record owner), false⟩

private abbrev Defaults := List (String × Expr)

/-- Every explicit initializer of a scalar or reference field runs in the context
    of the new object. Match it by ID, then emit statements in declaration order. -/
private def initializers (s : Source) (idx : Index) (ctor : Json)
    (fields : List Param) (defaults : Defaults) (xs : List Json) : Check (List Stmt) := do
  let mut inits := []
  for init in xs do
    let target := field init "anyInit"
    let id := str target "id"
    unless kind target == "FieldDecl" && fields.any (·.id == id) do
      s.reject ctor "base or delegating constructor initializer"
    let [x] := children init | s.reject ctor "unexpected field initializer"
    let e ← if kind x == "CXXDefaultInitExpr" then do
        let some e := defaults.lookup id | s.reject ctor "missing default member initializer"
        pure e
      else expr s idx x
    inits := (id, e) :: inits
  return fields.filterMap fun f => (inits.lookup f.id).map (.fieldInit f)

private def method (s : Source) (idx : Index) (owner : String) (fields : List Param)
    (defaults : Defaults) (j : Json) : Check Func := do
  let name := str j "mangledName"
  if flag j "variadic" || name.isEmpty || flag j "virtual" ||
      str j "storageClass" == "static" || (str j "name").startsWith "operator" then
    s.reject j "unsupported class function"
  let (params, rest) ← parameters s idx j
  let result ← resultType s idx j
  let inits := rest.takeWhile fun x => kind x == "CXXCtorInitializer"
  let [body] := rest.drop inits.length | s.reject j "expected an inline member definition"
  unless kind body == "CompoundStmt" do s.reject body "unsupported member body"
  let pre ← initializers s idx j fields defaults inits
  let code ← stmt s idx 512 body
  return ⟨name, receiver owner :: params, result, .seq (pre ++ [code])⟩

private def zeroField (f : Param) (loc : String) : Stmt :=
  .fieldInit f (.lit ⟨f.ty, .prvalue, loc⟩ 0)

/-- For a non-user-provided default constructor, value initialization first
    zero-initializes the non-reference fields. Plain default initialization
    leaves fields without an initializer indeterminate. -/
private def defaultCtor (owner : String) (fields : List Param) (defaults : Defaults)
    (loc : String) (zero : Bool) : Func :=
  let pre := if zero then (fields.filter (!·.isRef)).map (zeroField · loc) else []
  let init := fields.filterMap fun f => (defaults.lookup f.id).map (.fieldInit f)
  ⟨defaultName owner zero, [receiver owner], .void, .seq (pre ++ init)⟩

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
  ⟨aggregateName owner count, receiver owner :: params, .void, .seq (init ++ tail)⟩

def readRecord (s : Source) (idx : Index) (r : Json) : Check (Record × List Func) := do
  let name := str r "name"
  if name.isEmpty || str r "tagUsed" == "union" || !(field r "bases").isNull then
    s.reject r "anonymous record, union or inheritance"
  let members := (children r).filter fun m => !flag m "isImplicit"
  for m in members do checkAttributes s m
  let fieldDecls := members.filter fun m => kind m == "FieldDecl"
  let fields ← fieldDecls.mapM fun m => do
    if flag m "isBitfield" || (children m).length != (flag m "hasInClassInitializer").toNat ||
        (str m "name").isEmpty then
      s.reject m "bit-field, attribute or unnamed field"
    let f ← binding s idx m
    match f.ty with
    | .record _ | .array .. | .void => s.reject m "non-scalar field"
    | _ => pure f
  let mut defaults : Defaults := []
  for m in fieldDecls do
    if let [x] := children m then defaults := (str m "id", ← expr s idx x) :: defaults
  let mut dtor := none
  let mut funcs := []
  for m in members do
    match kind m with
    | "FieldDecl" | "AccessSpecDecl" => continue
    | "CXXConstructorDecl" | "CXXDestructorDecl" | "CXXMethodDecl" =>
      if str m "explicitlyDefaulted" == "default" || flag m "explicitlyDeleted" then continue
      let f ← method s idx name fields defaults m
      if kind m == "CXXDestructorDecl" then dtor := some f.name
      funcs := f :: funcs
    | _ => s.reject m "unsupported class member"
  if !defaults.isEmpty then
    for zero in [false, true] do
      funcs := defaultCtor name fields defaults (s.loc r) zero :: funcs
  if flag (field r "definitionData") "isAggregate" then
    funcs := aggregate name fields defaults (s.loc r) none :: funcs
    for (f, n) in fields.zipIdx do
      if (defaults.lookup f.id).isSome then
        funcs := aggregate name fields defaults (s.loc r) (some n) :: funcs
  return (⟨name, fields, dtor⟩, funcs)

end Theseus.Frontend
