import Theseus.Frontend.SystemHeaders
import Theseus.Frontend.Integral
import Theseus.Binding

namespace Theseus.Frontend
open Lean (Json)

open Integral (assignmentOps arithmeticOps)
private def sequencedOps := [",", "&&", "||", "<<", ">>"]

/-- A direct access to a non-reference local variable or parameter cannot alias
    any distinct non-reference local variable or parameter ([basic.compound]). -/
private def directLocalId? : Nat → Json → Option String
  | 0, _ => none
  | n + 1, j =>
    match kind j, children j with
    | "ParenExpr", [x] => directLocalId? n x
    | "ImplicitCastExpr", [x] =>
      if str j "castKind" == "NoOp" then directLocalId? n x else none
    | "DeclRefExpr", [] =>
      let d := field j "referencedDecl"
      let id := str d "id"
      let ty := qual d
      if ["VarDecl", "ParmVarDecl"].contains (kind d) && !id.isEmpty && !ty.contains "&" then
        some id
      else none
    | _, _ => none

private structure Accesses where
  directReads : List String := []
  directWrites : List String := []
  anyRead : Bool := false
  anyWrite : Bool := false

private def Accesses.merge (a b : Accesses) : Accesses :=
  { directReads := a.directReads ++ b.directReads
    directWrites := a.directWrites ++ b.directWrites
    anyRead := a.anyRead || b.anyRead
    anyWrite := a.anyWrite || b.anyWrite }

private def Accesses.hasRead (a : Accesses) : Bool := a.anyRead || !a.directReads.isEmpty
private def Accesses.hasWrite (a : Accesses) : Bool := a.anyWrite || !a.directWrites.isEmpty

private def Accesses.conflicts (x y : Accesses) : Bool :=
  (x.anyWrite && (y.hasRead || y.hasWrite)) ||
  (y.anyWrite && (x.hasRead || x.hasWrite)) ||
  (x.hasWrite && y.anyRead) ||
  (y.hasWrite && x.anyRead) ||
  x.directWrites.any (fun id => y.directReads.contains id || y.directWrites.contains id) ||
  y.directWrites.any (fun id => x.directReads.contains id || x.directWrites.contains id)

/-- Conservatively approximate memory accesses in an operand, including those
    in argument expressions. Distinct non-reference locals cannot alias each
    other, while indirect accesses, references, and shared locals still conflict.
    Function body execution is indeterminately sequenced with other evaluations
    under [intro.execution]. -/
private def accesses : Nat → Json → Accesses
  | 0, _ => { anyRead := true, anyWrite := true }
  | n + 1, j =>
    let op := str j "opcode"
    if str j "castKind" == "LValueToRValue" then
      match children j with
      | [x] =>
        if let some id := directLocalId? n x then { directReads := [id] }
        else Accesses.merge { anyRead := true } (accesses n x)
      | xs => xs.foldl (fun acc c => Accesses.merge acc (accesses n c)) { anyRead := true }
    else if op == "++" || op == "--" then
      match children j with
      | [x] =>
        if let some id := directLocalId? n x then { directReads := [id], directWrites := [id] }
        else Accesses.merge { anyRead := true, anyWrite := true } (accesses n x)
      | xs => xs.foldl (fun acc c => Accesses.merge acc (accesses n c)) { anyRead := true, anyWrite := true }
    else if assignmentOps.contains op then
      match children j with
      | [lhs, rhs] =>
        let l := if let some id := directLocalId? n lhs then
            { directReads := if op == "=" then [] else [id], directWrites := [id] }
          else Accesses.merge { anyRead := op != "=", anyWrite := true } (accesses n lhs)
        Accesses.merge l (accesses n rhs)
      | xs => xs.foldl (fun acc c => Accesses.merge acc (accesses n c)) { anyWrite := true }
    else
      let base : Accesses := {
        anyRead := kind j == "BuiltinBitCastExpr"
        anyWrite := kind j == "CXXDeleteExpr" || kind j == "CXXPseudoDestructorExpr" ||
          (kind j == "MemberExpr" && (str j "name").startsWith "~") ||
          (kind j == "CXXNewExpr" && flag j "isPlacement") }
      (children j ++ filler j).foldl (fun acc c => Accesses.merge acc (accesses n c)) base

/-- A declaration ID repeats across recursive calls. An initializer using
    its own ID needs the current activation's storage before evaluation. -/
def usesDecl (id : String) : Nat → Json → Bool
  | 0, _ => true
  | n + 1, j =>
    str (field j "referencedDecl") "id" == id ||
    (children j ++ filler j).any (usesDecl id n)

private def checkBinary (s : Source) (idx : Index) (i : Info) (j x y : Json) :
    Check String := do
  let op := str j "opcode"
  Integral.checkBinary s j x y
  if kind j == "CompoundAssignOperator" then
    for key in ["computeLHSType", "computeResultType"] do
      let type := field j key
      let name := (field type "desugaredQualType").getStr?.toOption.getD (str type "qualType")
      let t ← readTy s idx j 32 name
      unless t == i.ty do s.reject j "compound assignment with promoted left operand"
  if arithmeticOps.contains op then
    let ax := accesses 512 x
    let ay := accesses 512 y
    if Accesses.conflicts ax ay then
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

/-- [expr.new]/9.1 tests negativity before the conversion to size_t. Only
    Clang's outer implicit conversion belongs to new[]. Explicit casts and
    the usual arithmetic conversions inside the bound still take effect. -/
private def arrayBound (s : Source) (j : Json) (converted : Expr) : Check Expr := do
  unless converted.info.ty == .ulong && converted.info.cat == .prvalue do
    s.reject j "expected a size_t array bound"
  if kind j == "ImplicitCastExpr" && str j "castKind" == "IntegralCast" &&
      !flag j "isPartOfExplicitCast" then
    let .cast _ "IntegralCast" before := converted | s.reject j "malformed new[] bound conversion"
    unless before.info.cat == .prvalue && [Ty.uchar, .int, .uint, .long, .ulong, .bool].contains before.info.ty do
      s.reject j "expected an integral array bound"
    return before
  return converted

/-- Clang gives both list forms an explicit prefix and an optional filler
    for the remaining elements. With a runtime bound the type can name
    just the prefix, even when the filler is present. -/
private def checkNewList (s : Source) (idx : Index) (j x : Json) (base : Ty) (n : Nat) :
    Check Unit := do
  let some form := aggregateForm? x | return ()
  let xs := children x
  let fs := filler x
  let count := if fs.isEmpty then xs.length else fs.length - 1
  unless count ≤ n && (if fs.isEmpty then count == n else xs.isEmpty) do
    s.reject x "malformed new[] initializer prefix"
  if form == .parens && (str j "initStyle" != "call" || count == 0) then
    s.reject x "expected a nonempty parenthesized new[] initializer"
  for item in xs ++ fs do
    unless (← info s idx item).ty == base do s.reject item "new[] element type mismatch"

private def allowedCasts := ["LValueToRValue", "IntegralCast", "IntegralToBoolean",
  "NoOp", "ToVoid", "ArrayToPointerDecay", "PointerToBoolean", "NullToPointer",
  "PointerToIntegral", "IntegralToPointer", "FloatingCast", "IntegralToFloating",
  "FloatingToIntegral", "FloatingToBoolean"]

private def bitCast (s : Source) (j : Json) (i : Info) (x : Expr) : Check Expr := do
  match i.ty, x.info.ty with
  | .float32, .uint | .uint, .float32 | .float64, .ulong | .ulong, .float64 =>
    -- The builtin reads an object representation. Clang materializes
    -- prvalues but supplies no separate load for a glvalue operand.
    let arg := if x.info.cat == .prvalue then x else
      .cast {x.info with cat := .prvalue} "LValueToRValue" x
    return .cast i "BitCast" arg
  | _, _ => s.reject j "bit cast requires equal-width floating and unsigned integer types"

private def memberBase (s : Source) (j : Json) (base : Expr) : Check Expr := do
  unless flag j "isArrow" do return base
  let .ptr ty := base.info.ty | s.reject j "expected a pointer to a record"
  return .unary ⟨ty, .lvalue, s.loc j⟩ "*" false base

/-- The machine sequences a method receiver before its arguments. For
    equality in operator notation the operands are unsequenced. Permit
    only naming a fixed object or dereferencing the implicit this pointer,
    without a mutable load, call or other effect in the left operand. -/
private def fixedReceiver : Nat → Json → Bool
  | 0, _ => false
  | n+1, j =>
    str j "valueCategory" == "lvalue" &&
    match kind j, children j with
    | "DeclRefExpr", [] => ["VarDecl", "ParmVarDecl"].contains (kind (field j "referencedDecl"))
    | "UnaryOperator", [x] => str j "opcode" == "*" && kind x == "CXXThisExpr"
    | "ParenExpr", [x] => fixedReceiver n x
    | "ImplicitCastExpr", [x] => str j "castKind" == "NoOp" && fixedReceiver n x
    | _, _ => false

/-- Assignment checks both operands before using receiver-first lowering.
    Reading an ordinary named pointer to designate an object is independent
    of the other operand's equally restricted reads. Comparisons still need
    a fixed receiver because their right operand can have side effects. -/
private def assignmentObject (depth : Nat) (j : Json) : Bool :=
  fixedReceiver depth j ||
    match kind j, children j with
    | "UnaryOperator", [load] =>
      str j "opcode" == "*" && str j "valueCategory" == "lvalue" &&
      kind load == "ImplicitCastExpr" && str load "castKind" == "LValueToRValue" &&
      match children load with
      | [ptr] => kind ptr == "DeclRefExpr" && fixedReceiver depth ptr &&
                 !(qual ptr).contains "volatile"
      | _ => false
    | _, _ => false

def constructorName (s : Source) (idx : Index) (i : Info) (j : Json) : Check String := do
  let .record owner := i.ty | s.reject j "expected record construction"
  let sig := str (field j "ctorType") "qualType"
  let [(_, target)] := idx.constructors.filter (·.1 == (owner, sig))
    | s.reject j s!"cannot resolve constructor '{owner}' of type '{sig}'"
  let name := target.name
  unless ["complete", "virtual base", "non-virtual base"].contains (str j "constructionKind") do
    s.reject j "unsupported construction kind"
  if flag j "zeroing" then
    unless target.generatedDefault && (children j).isEmpty do
      s.reject j "zero-initialization requires an implicit or defaulted default constructor"
    if !name.isEmpty then return "zero:" ++ name
    if !idx.nested.contains owner && idx.withDefaults.contains owner then
      return "zero:" ++ defaultName owner
    unless target.trivialDefault do
      s.reject j "missing nontrivial default constructor body for value-initialization"
    return "zero"
  if name.isEmpty && (idx.nested.contains owner ||
      (idx.arrayOwners.contains owner && !(children j).isEmpty)) then
    s.reject j "missing implicit constructor body for nested object"
  if name.isEmpty && (children j).isEmpty && idx.withDefaults.contains owner then
    return defaultName owner
  return if flag j "list" && !name.isEmpty then "{}" ++ name else name

/-- A synthesized omitted class member has its entire range at the closing
    brace. Reject a later explicit designator, including ambiguous macro ranges. -/
private def omitted (j x : Json) : Bool :=
  if ["CXXDefaultInitExpr", "ImplicitValueInitExpr"].contains (kind x) then true
  else
    let close := field (field (field j "range") "end") "offset"
    !close.isNull && ["CXXConstructExpr", "InitListExpr"].contains (kind x) &&
      field (field (field x "range") "begin") "offset" == close &&
      field (field (field x "range") "end") "offset" == close

/-- Clang's JSON does not encode the qualification flag of a MemberExpr.
    For an ordinary token range the final token before the method name is
    either a member access operator, a scope operator, or absent (implicit this).
    Refuse uncertain ranges instead of accidentally dispatching a qualified call. -/
private def callTarget (s : Source) (idx : Index) (j : Json) (fn : String) : Check String := do
  unless idx.classes.any (fun (_, c) => c.virtuals.any (·.2 == fn)) do return fn
  let range := field j "range"
  let some start := (field (field range "begin") "offset").getNat?.toOption
    | s.reject j "macro in virtual call"
  let some stop := (field (field range "end") "offset").getNat?.toOption
    | s.reject j "macro in virtual call"
  let some pre := String.fromUTF8? (s.bytes.extract start stop)
    | s.reject j "invalid virtual call range"
  let pre := pre.trimAscii.toString
  if pre.endsWith "::" then return fn
  if pre.isEmpty || pre.endsWith "." || pre.endsWith "->" then return "virtual:" ++ fn
  s.reject j "ambiguous virtual call qualification"

private def basePath (s : Source) (idx : Index) (j : Json) : Check (List (String × Bool)) := do
  let path := ((field j "path").getArr?.toOption.getD #[]).toList
  if path.isEmpty then s.reject j "missing base path"
  if !idx.emptyTags.isEmpty then
    if let [item] := path then
      let ty ← readTy s idx j 32 (qual j)
      if let .record name := ty then
        if idx.emptyTags.contains name && str item "name" == "integral_constant" then
          return [(name, flag item "isVirtual")]
  path.mapM fun item => do
    let name := str item "name"
    unless idx.records.contains name do s.reject j "unknown class on base path"
    return (name, flag item "isVirtual")

def stdArrayBase (s : Source) (idx : Index) (j : Json) : Check Expr := do
  let d := field j "referencedDecl"
  unless kind j == "DeclRefExpr" && kind d == "VarDecl" && (stdArraySize idx (qual j)).isSome do
    s.reject j "expected a direct reference to a local std::array<int, N>"
  return .var (← info s idx j) (str d "id")

/-- Follow only the result-preserving wrappers recognized by the machine
    when routing a constructor to the named local or heap destination. -/
def directConstruction : Expr → Bool
  | .construct ⟨.record _, .prvalue, _⟩ ..
  | .aggregate ⟨.record _, .prvalue, _⟩ .. => true
  | .cast ⟨.record _, .prvalue, _⟩ "NoOp" x
  | .cast ⟨.record _, .prvalue, _⟩ "CXXBindTemporaryExpr" x => directConstruction x
  | .binary ⟨.record _, .prvalue, _⟩ "," _ x => directConstruction x
  -- A throw arm unwinds without supplying a result object.
  | .cond ⟨.record _, .prvalue, _⟩ _ (.raise ..) x
  | .cond ⟨.record _, .prvalue, _⟩ _ x (.raise ..) => directConstruction x
  | .cond ⟨.record _, .prvalue, _⟩ _ a b => directConstruction a && directConstruction b
  | _ => false

/-- An aggregate element is part of the enclosing full-expression, even
    when Clang reuses a default member initializer with a cleanup wrapper.
    Keep wrappers inside the element and remove only its outer boundary. -/
def aggregateElement : Expr → Expr
  | .cleanup _ x => aggregateElement x
  | e => e

/-- The compiler can synthesize an outer CXXConstructExpr prvalue for
    `throw x`. Check for a source-level T(...) or T{...} before lowering,
    while allowing Clang's lifetime wrapper and source parentheses. -/
private def explicitException (name : String) : Nat → Json → Bool
  | 0, _ => false
  | n + 1, j =>
    qual j == name && str j "valueCategory" == "prvalue" &&
    match kind j, children j with
    | "ParenExpr", [x] | "CXXBindTemporaryExpr", [x] => explicitException name n x
    | "CXXFunctionalCastExpr", [_] | "CXXTemporaryObjectExpr", _ => true
    | _, _ => false

/-- Also exclude explicit copies such as T(x). For these flat records,
    the implicit copy/move uses the unnamed constructor with one argument. -/
private def exceptionConstruction : Expr → Bool
  | .cast _ "NoOp" x | .cast _ "CXXBindTemporaryExpr" x => exceptionConstruction x
  | .aggregate ⟨.record _, .prvalue, _⟩ .. => true
  | .construct ⟨.record _, .prvalue, _⟩ ctor args => !ctor.isEmpty || args.isEmpty
  | _ => false

private def unparen : Nat → Json → Json
  | 0, j => j
  | n + 1, j =>
    match kind j, children j with
    | "ParenExpr", [x] => unparen n x
    | _, _ => j

/-- Preserve the selected declaration, including a reference's own ID.
    Only parentheses may intervene between the operation and that name. -/
def localTargetId? (ids : List (String × String)) (name : String) (j : Json) : Option String := do
  let d := field j "referencedDecl"
  let id := str d "id"
  guard (kind j == "DeclRefExpr" && (children j).isEmpty && kind d == "VarDecl" &&
    str j "valueCategory" == "lvalue" && qual j == name && !id.isEmpty && ids.lookup id == some name)
  return id

private def intTarget (s : Source) (idx : Index) (j : Json) : Check String := do
  let some id := localTargetId? idx.reusableLocals "int" (unparen 512 j)
    | s.reject j "expected a direct mutable automatic int local in main or an eligible int& alias"
  return id

/-- [basic.life]/8. Each owned class member must itself have ordinary,
    non-overlapping subobjects. Check each distinct class once, before
    type erasure. Pointers and scalar references do not own their targets. -/
private def checkClassFields (s : Source) (idx : Index) (site : Json) :
    Nat → List String → ClassInfo → Check (List String)
  | 0, _, _ => s.reject site "cyclic class lifetime target"
  | depth + 1, seen, cls => do
    unless cls.direct.isEmpty && cls.virtualBases.isEmpty && cls.virtuals.isEmpty &&
        !cls.virtualDtor do s.reject site "class lifetime target requires no bases or virtual functions"
    let mut checked := seen
    for f in cls.fields do
      let ty := str (field f "type") "qualType" ++ " " ++ qual f
      let tokens := ((ty.replace "*" " ").replace "&" " ").splitOn " "
      if tokens.contains "const" || tokens.contains "volatile" then
        s.reject site "class lifetime target requires unqualified fields"
      let member ← binding s idx f
      match member.ty with
      | .record child =>
        if member.isRef then s.reject site "class lifetime target requires scalar fields for references"
        unless checked.contains child do
          let some nested := idx.classes.lookup child | s.reject site "missing class member definition"
          let done ← checkClassFields s idx site depth checked nested
          checked := child :: done
      | .array .. | .void =>
        s.reject site "class lifetime target requires scalar fields or ordinary class members"
      | _ => pure ()
    return checked

/-- [basic.life]/8–9. Require a complete mutable object of the exact
    class being replaced, even when selected through a local reference. -/
private def classTarget (s : Source) (idx : Index) (j : Json) (name : String) :
    Check (String × ClassInfo) := do
  let x := unparen 512 j
  let some id := localTargetId? idx.reusableLocals name x
    | s.reject x "expected a direct mutable automatic local of the same class in main or an eligible class reference"
  let some cls := idx.classes.lookup name | s.reject x "missing class lifetime target"
  let _ ← checkClassFields s idx x idx.classes.length [] cls
  return (id, cls)

/-- The reserved non-allocating overload takes void*. Inspect its implicit
    conversion so accepting a destination cannot drop any side effects. -/
private def placementTarget (s : Source) (cast : Json) (pointer error : String) : Check Json := do
  let [addr] := children cast | s.reject cast error
  let addr := unparen 512 addr
  let [x] := children addr | s.reject addr error
  unless kind cast == "ImplicitCastExpr" && str cast "castKind" == "BitCast" &&
      qual cast == "void *" && kind addr == "UnaryOperator" && str addr "opcode" == "&" &&
      qual addr == pointer do s.reject cast error
  return x

/-- Clang lists the initializer before the placement argument. Check the
    [new.delete.placement] signatures and the direct address first. Keep
    the initializer as a separate operand so the machine can reuse storage
    before any initializer effect ([expr.new]/23,25 and CWG 2721). -/
private def placement (s : Source) (idx : Index) (j : Json) (i : Info)
    (sub : Json → Check Expr) : Check Expr := do
  let alloc := field j "operatorNewDecl"
  let free := field j "operatorDeleteDecl"
  let expected := "expected global ::new from <new> for one mutable int or class object"
  unless idx.standardHeaders && s.includesNew && flag j "isGlobal" && !flag j "isArray" &&
      i.cat == .prvalue && kind alloc == "FunctionDecl" && str alloc "name" == "operator new" &&
      qual alloc == "void *(std::size_t, void *) noexcept" &&
      kind free == "FunctionDecl" && str free "name" == "operator delete" &&
      qual free == "void (void *, void *) noexcept" do
    s.reject j expected
  if let .ptr (.record name) := i.ty then
    unless qual j == name ++ " *" do s.reject j expected
    -- Even bare X supplies a constructor. Clang encodes preliminary zeroing
    -- and braced operand order on this child, independently of initStyle.
    let [init, cast] := children j | s.reject j "expected one placement constructor and address"
    let x ← placementTarget s cast (qual j) "expected the address of a direct same-class local or reference"
    let (id, _) ← classTarget s idx x name
    unless kind init == "CXXConstructExpr" && str init "constructionKind" == "complete" &&
        qual init == name && str init "valueCategory" == "prvalue" do
      s.reject init "expected a direct complete class constructor in placement new"
    let e ← sub init
    let .construct .. := e | s.reject init "missing placement constructor"
    return .placeClass i id name e
  unless qual j == "int *" do s.reject j expected
  -- [expr.new]/22.1 and [dcl.init]/7.3. Bare int has no initializer
  -- and no initStyle key. Both int() and int{} supply a zero value.
  let (init, cast) ← match (j.getObjVal? "initStyle").toOption, children j with
    | none, [cast] => pure (none, cast)
    | some (.str "call"), [e, cast] =>
      if kind e == "InitListExpr" then s.reject e "unexpected placement initializer list"
      else pure (some e, cast)
    | some (.str "list"), [e, cast] =>
      if kind e != "InitListExpr" then s.reject e "expected a placement initializer list"
      else pure (some e, cast)
    | _, _ => s.reject j "unexpected placement arguments or initializer style"
  let x ← placementTarget s cast "int *"
    "expected the address of a direct int local or int& alias in placement new"
  let id ← intTarget s idx x
  let some init := init | return .place i id none
  let value ← sub init
  unless qual init == "int" && value.info.ty == .int && value.info.cat == .prvalue do
    s.reject init "placement new requires an int prvalue initializer"
  return .place i id (some value)

structure UnionAccess where
  owner : String
  member : Param
  mixed : Bool

def unionSpelling (j : Json) : String :=
  let t := qual j
  if t.startsWith "union " then (t.drop 6).toString else t

/-- A member ID identifies its variant even when two fields have the
    same type. Restrict the object expression to a direct local name so
    that looking it up cannot discard a conversion or another effect. -/
def unionAccess? (s : Source) (idx : Index) (j : Json) : Check (Option UnionAccess) := do
  unless kind j == "MemberExpr" do return none
  let id := str j "referencedMemberDecl"
  let some (name, fields, f) := idx.unions.findSome? (fun (name, fields) =>
      (fields.find? (·.id == id)).map (fun f => (name, fields, f))) | return none
  let [base] := children j | s.reject j "missing union member base"
  let decl := field base "referencedDecl"
  unless !flag j "isArrow" && kind base == "DeclRefExpr" && kind decl == "VarDecl" &&
      unionSpelling base == name && unionSpelling decl == name && !(str decl "id").isEmpty &&
      str j "valueCategory" == "lvalue" do
    s.reject j "union member requires a direct automatic union local"
  return some ⟨str decl "id", f, fields.any (·.ty != f.ty)⟩

private def tySize? : Ty → Option Nat
  | .bool | .uchar => some 1
  | .int | .uint | .float32 => some 4
  | .long | .ulong | .float64 | .ptr _ => some 8
  | .array elem n => (tySize? elem).map (· * n)
  | _ => none

/-- Pass the automatic destination only through syntax which initializes
    that object or designates the corresponding temporary. The default
    recursive call is a barrier, including arguments and new-initializers. -/
private def readExpr (s : Source) (idx : Index) :
    Nat → Bool → Option Binding.Site → Json → Check Expr
  | 0, _, _, j => s.reject j "expression nesting limit"
  | depth + 1, newArray, site, j => do
    unless (field j "fpoptions").isNull do s.reject j "nondefault floating-point options"
    let i ← info s idx j newArray
    let read := readExpr s idx depth false
    let along := fun edge => read (Binding.advance site edge)
    let sub := along .barrier
    let selected := if i.cat == .prvalue then Binding.Edge.value else .project
    match kind j, children j with
    | "IntegerLiteral", [] =>
      let some n := (str j "value").toInt? | s.reject j "invalid integer literal"
      return .lit i n
    | "UnaryExprOrTypeTraitExpr", [] =>
      unless str j "name" == "sizeof" && i.ty == .ulong && i.cat == .prvalue do
        s.reject j "unsupported type trait expression"
      let argType := field j "argType"
      let name := (field argType "desugaredQualType").getStr?.toOption.getD (str argType "qualType")
      if name.isEmpty then s.reject j "missing sizeof argument type"
      let ty ← readTy s idx j 32 name
      let some bytes := tySize? ty | s.reject j s!"unsupported sizeof target '{name}'"
      return .lit i bytes
    | "FloatingLiteral", [] =>
      let value := str j "value"
      unless value.toList.any Char.isDigit &&
          value.toList.all (fun c => c.isDigit || ['.', 'e', 'E', '+', '-'].contains c) do
        s.reject j "non-finite floating literal"
      return .fpLit i value
    | "BuiltinBitCastExpr", [x] => bitCast s j i (← sub x)
    | "SubstNonTypeTemplateParmExpr", [param, x] =>
      unless kind param == "NonTypeTemplateParmDecl" &&
          ["IntegerLiteral", "CXXBoolLiteralExpr"].contains (kind x) do
        s.reject j "unsupported non-type template substitution"
      sub x
    | "CXXBoolLiteralExpr", [] => return .lit i (if flag j "value" then 1 else 0)
    | "CXXNullPtrLiteralExpr", [] => return .lit i 0
    | "DeclRefExpr", [] =>
      if (stdArraySize idx (qual j)).isSome then s.reject j "unsupported use of a std::array object"
      let decl := field j "referencedDecl"
      unless ["VarDecl", "ParmVarDecl"].contains (kind decl) do
        s.reject j "unsupported declaration reference"
      Integral.checkRef s j decl
      return .var i (str decl "id")
    | "ParenExpr", [x] => read site x
    | "ImplicitCastExpr", [x] | "CXXStaticCastExpr", [x] | "CStyleCastExpr", [x]
    | "CXXReinterpretCastExpr", [x] | "CXXFunctionalCastExpr", [x] =>
      let k := str j "castKind"
      Integral.checkCast s j x
      if k == "LValueToRValue" && !idx.unions.isEmpty then
        if let some u ← unionAccess? s idx (unparen depth x) then
          unless i.ty == u.member.ty do s.reject j "union member read type mismatch"
          return .unionRead i u.owner u.member.id
      if k == "DerivedToBase" || k == "UncheckedDerivedToBase" then
        -- A C-style cast can drop the pointee's const in this implicit
        -- conversion. The enclosing NoOp then sees an unqualified source.
        if (qual x).startsWith "const " && !(qual j).startsWith "const " then
          s.reject j "base conversion discards const"
        return .baseCast i (← basePath s idx j) (← along .project x)
      -- The conversion wrapper preserves the destination. The selected
      -- constructor's arguments, if any, remain separate operands.
      if k == "ConstructorConversion" then return ← along .value x
      if k == "PointerToIntegral" && (qual x).contains "const" then
        s.reject j "integer token for pointer to const"
      if idx.hasOverlap && ["PointerToIntegral", "IntegralToPointer"].contains k then
        s.reject j "integer pointer token in program with overlapping members"
      if kind j == "CStyleCastExpr" && k == "NoOp" && (qual x).contains "const" &&
          (i.cat != .prvalue || (qual j).contains "*") then
        s.reject j "C-style cast of const object"
      unless allowedCasts.contains k do s.reject j s!"unsupported cast '{k}'"
      let route := match k with
        | "NoOp" => selected
        | "ArrayToPointerDecay" => .decay
        | _ => .barrier
      return .cast i k (← along route x)
    | "UnaryOperator", [x] =>
      let op := str j "opcode"
      unless ["+", "-", "!", "~", "++", "--", "&", "*"].contains op do
        s.reject j s!"unsupported unary operator '{op}'"
      Integral.checkUnary s j x
      return .unary i op (flag j "isPostfix") (← sub x)
    | "BinaryOperator", [x, y] | "CompoundAssignOperator", [x, y] =>
      let op ← checkBinary s idx i j x y
      let lhs ← sub x
      if op != "," then return .binary i op lhs (← sub y)
      let rhs := Binding.advance site selected
      let idx := if rhs == some .result then {idx with commaResult := true} else idx
      return .binary i op lhs (← readExpr s idx depth false rhs y)
    | "ConditionalOperator", [c, x, y] =>
      Integral.checkConditional s j c x y
      return .cond i (← sub c) (← along selected x) (← along selected y)
    | "CallExpr", f :: args =>
      if SystemHeaders.assertionFailure idx j f args then return .call i assertionTarget []
      if let some (dst, src, count) := SystemHeaders.memcpyCall? f args then
        let dst' ← sub dst
        let src' ← sub src
        let count' ← sub count
        unless (match dst'.info.ty with | .ptr _ => true | _ => false) &&
            (match src'.info.ty with | .ptr _ => true | _ => false) &&
            count'.info.ty == .ulong do
          s.reject j "unsupported std::memcpy argument types"
        return .call i memcpyTarget [dst', src', count']
      if kind f == "CXXPseudoDestructorExpr" then
        let [x] := children f | s.reject f "expected scalar pseudo-destructor receiver"
        unless args.isEmpty && i.ty == .void do s.reject j "invalid scalar pseudo-destructor call"
        return .endInt i (← intTarget s idx x)
      if str f "castKind" == "BuiltinFnToFnPtr" then
        if let [decl] := children f then
          if constantBuiltin decl && args.isEmpty then return .isConstant i
          let ref := field decl "referencedDecl"
          if kind decl == "DeclRefExpr" && kind ref == "FunctionDecl" && str ref "name" == "move" &&
              idx.stdMoves.lookup (str ref "id") == some (qual ref) then
            let [arg] := args | s.reject j "expected a single std::move argument"
            -- A function call is a lifetime-extension barrier, including
            -- when the only operation is this reference-preserving cast.
            let x ← sub arg
            unless i.cat == .xvalue && x.info.cat != .prvalue && i.ty == x.info.ty do
              s.reject j "expected std::move to preserve the argument object"
            return .cast i "NoOp" x
        s.reject j "unsupported compiler builtin"
      let name ← callee s idx depth f
      let vs ← args.mapM sub
      if idx.specializations.contains name then return .specialization i name vs
      return .call i name vs
    | "CXXThrowExpr", [] => return .raise i none
    | "CXXThrowExpr", [x] =>
      let v ← sub x
      match v.info.ty with
      | .int => pure ()
      | .record name =>
        checkExceptionClass s idx j name
        unless explicitException name 512 x && exceptionConstruction v do
          s.reject x "expected a directly constructed exception prvalue"
      | _ => s.reject j "only int exceptions and simple class prvalues are supported"
      return .raise i (some v)
    | "CXXThisExpr", [] =>
      return .cast i "LValueToRValue" (.var {i with cat := .lvalue} "this")
    | "MemberExpr", [x] =>
      if (← unionAccess? s idx j).isSome then
        s.reject j "union member requires a direct read or discarded assignment"
      let id := str j "referencedMemberDecl"
      if !idx.emptyTags.isEmpty && !(idx.classes.any fun (_, c) => (c.members.lookup id).isSome) then
        s.reject j "unmodeled member in system-header input"
      let dot := !flag j "isArrow" && site == some .reference &&
        idx.classes.any (fun (_, c) => c.members.lookup id == some false)
      let base ← along (if dot then .project else .barrier) x
      return .member i (← memberBase s j base) id
    | "CXXMemberCallExpr", f :: args =>
      let [x] := children f | s.reject j "expected a direct method call"
      if (str f "name").startsWith "~" then
        unless kind f == "MemberExpr" && !flag f "isArrow" && args.isEmpty &&
            i.ty == .void && i.cat == .prvalue do
          s.reject j "expected a direct class destructor call"
        let name := (str f "name").drop 1 |>.toString
        let (id, cls) ← classTarget s idx x name
        unless cls.destructorId == some (str f "referencedMemberDecl") do
          s.reject f "unresolved class destructor"
        return .endClass i id name
      let some fn := idx.methods.lookup (str f "referencedMemberDecl")
        | s.reject j "unresolved member function"
      let base ← memberBase s f (← sub x)
      let ptr := Expr.unary ⟨.ptr base.info.ty, .prvalue, s.loc f⟩ "&" false base
      return .call i (← callTarget s idx f fn) (ptr :: (← args.mapM sub))
    | "CXXDefaultArgExpr", [x] =>
      let .record name := i.ty | s.reject j "expected a class default argument"
      unless idx.linkedHeader && idx.emptyClasses.contains name && i.cat == .prvalue &&
          kind x == "CXXTemporaryObjectExpr" && (children x).isEmpty do
        s.reject x "expected a trivial empty default argument"
      -- The default expression is located in its declaring header.
      let file := str (position x) "file"
      let source ← if file.isEmpty then pure s else do
        let some src := idx.pathSources.lookup file | s.reject x "unknown default argument origin"
        pure src
      let e ← readExpr source idx depth false none x
      unless e.info.ty == i.ty && e.info.cat == .prvalue do
        s.reject j "inconsistent default argument"
      return e
    | "CXXConstructExpr", args | "CXXTemporaryObjectExpr", args =>
      if let .array item _ := i.ty then
        -- Clang stamps the selected leaf constructor with the whole array
        -- type. One repeated initializer per dimension preserves row order.
        let .record name := item.arrayShape.1 | s.reject j "expected an array of class objects"
        unless args.isEmpty do s.reject j "array constructor arguments"
        let elem := {i with ty := .record name}
        let ctor ← constructorName s idx elem j
        return arrayFill i.atLoc (some (.construct elem ctor [])) i.ty
      return .construct i (← constructorName s idx i j) (← args.mapM sub)
    | "ExprWithCleanups", [x] => return .cleanup i (← read site x)
    | "MaterializeTemporaryExpr", [x] =>
      let duration := str j "storageDuration"
      let owner := str (field j "extendingDecl") "id"
      let result := Binding.advance site .materialize
      unless duration == "full expression" ||
          (duration == "automatic" && idx.extending == some owner) do
        s.reject j "unsupported extension of temporary lifetime"
      -- [dcl.init]/17.6.1. An explicit same-type prvalue initializes the
      -- destination itself. Clang can omit its reference-member extensions.
      if result.isSome && duration == "full expression" then
        unless owner.isEmpty && !idx.commaResult do
          s.reject j "ambiguous lifetime extension of aggregate result"
      let e ← read result x
      return if duration == "automatic" || result.isSome then .extended i e else .cast i (kind j) e
    | "CXXBindTemporaryExpr", [x] => return .cast i (kind j) (← along .value x)
    | "ArraySubscriptExpr", [a, b] =>
      -- Only a direct ArrayToPointerDecay can continue this path. Either
      -- operand can be the array in built-in subscripting.
      return .binary i "[]" (← along .indexBase a) (← along .indexBase b)
    | "CXXOperatorCallExpr", f :: a :: args =>
      let [ref] := children f | s.reject j "unsupported overloaded operator"
      let target := field ref "referencedDecl"
      let name := str target "name"
      if name == "operator[]" && i.ty == .int then
        let [b] := args | s.reject j "unsupported overloaded operator"
        return .arrayAt i (← stdArrayBase s idx a) (← sub b)
      unless idx.linkedHeader && linkedOperator name args.length &&
          kind f == "ImplicitCastExpr" && str f "castKind" == "FunctionToPointerDecay" &&
          kind ref == "DeclRefExpr" && kind target == "CXXMethodDecl" do
        s.reject j "unsupported overloaded operator"
      if ["operator==", "operator!="].contains name && !fixedReceiver depth a then
        s.reject a "comparison requires a fixed receiver"
      let some fn := idx.methods.lookup (str target "id")
        | s.reject j "unresolved member operator"
      let base ← sub a
      -- In assignment notation the right operand precedes the left.
      -- Both must designate fixed objects without side effects, so the
      -- method-call evaluation of this before the argument is immaterial.
      if name == "operator=" then
        let [rhs] := args | s.reject j "expected an assignment source"
        let [src] := children rhs | s.reject rhs "expected a direct xvalue assignment source"
        unless assignmentObject depth a && kind rhs == "CXXStaticCastExpr" &&
            str rhs "castKind" == "NoOp" && str rhs "valueCategory" == "xvalue" &&
            assignmentObject depth src && (← info s idx rhs).ty == base.info.ty do
          s.reject j "move assignment requires fixed objects and a direct xvalue cast"
      let ptr := Expr.unary ⟨.ptr base.info.ty, .prvalue, s.loc f⟩ "&" false base
      return .call i fn (ptr :: (← args.mapM sub))
    | "InitListExpr", xs | "CXXParenListInitExpr", xs =>
      let some form := aggregateForm? j | s.reject j "expected an aggregate initializer"
      if let some n := stdArraySize idx (qual j) then
        unless form == .braces do s.reject j "parenthesized std::array initialization"
        let [elements] := xs | s.reject j "expected scalar std::array storage"
        let result ← sub elements
        unless result.info.ty == .array .int n do s.reject j "unexpected std::array layout"
        return result
      if let .record name := i.ty then
        -- [dcl.init.list]/3.2 relays the sole same-type aggregate prvalue.
        -- A glvalue copy/move has its own CXXConstructExpr from Clang.
        if let [x] := xs then
          if form == .braces && str x "valueCategory" == "prvalue" && kind x != "CXXDefaultInitExpr" &&
              (← info s idx x).ty == i.ty then
            unless idx.aggregates.contains name do
              s.reject j "single same-type prvalue in a non-aggregate list (CWG 2311)"
            return ← along .value x
        -- The defaulted suffix uses the new object as its receiver while
        -- remaining part of the caller's full-expression.
        let args := xs.takeWhile fun x => kind x != "CXXDefaultInitExpr"
        let tail := xs.drop args.length
        -- Parentheses have no designators. A synthesized value-init
        -- constructor can be located at the declarator rather than ')'.
        unless form == .parens || tail.all (omitted j) do
          s.reject j "explicit aggregate element after a default member initializer"
        unless idx.aggregates.contains name do s.reject j "missing selected constructor"
        if !tail.isEmpty && (idx.tails.lookup (name, form, args.length)).isNone then
          s.reject j "missing default aggregate suffix"
        -- Even a flat aggregate may use a completed earlier member in a
        -- later initializer. Evaluating all fields as call arguments loses it.
        let some cls := idx.classes.lookup name | s.reject j "missing aggregate fields"
        let refs := cls.slots.map (·.isRef) ++ cls.members.map Prod.snd
        unless args.length ≤ refs.length do s.reject j "excess aggregate initializers"
        let values ← (args.zip refs).mapM fun (x, ref) =>
          along (Binding.element form ref) x
        return .aggregate i form (values.map aggregateElement)
      if let .array elem _ := i.ty then
        match elem with
        | .record .. | .array .. => pure ()
        | _ => return .initList i ((← (← arrayItems s j).mapM sub).map aggregateElement)
        let sub := along .value
        match filler j with
        | [] => return .recordArray i ((← xs.mapM sub).map aggregateElement) none
        | fill :: items =>
          unless xs.isEmpty do s.reject j "unexpected record array filler"
          return .recordArray i ((← items.mapM sub).map aggregateElement) (some (aggregateElement (← sub fill)))
      unless form == .braces do s.reject j "expected an aggregate or array type"
      match xs with
      | [] => return .lit i 0
      | [x] => sub x
      | _ => s.reject j "unsupported initializer list"
    | "ImplicitValueInitExpr", [] | "CXXScalarValueInitExpr", [] =>
      if let .array .. := i.ty then
        if let .record _ := i.ty.arrayShape.1 then s.reject j "missing class array initializer"
        return arrayFill i.atLoc none i.ty
      return .lit i 0
    | "CXXNewExpr", xs =>
      if flag j "isPlacement" then return ← placement s idx j i sub
      let .ptr base := i.ty | s.reject j "expected a pointer result"
      if flag j "isArray" then
        let size :: rest := xs | s.reject j "missing new[] size"
        let bound ← arrayBound s size (← sub size)
        -- For a runtime bound Clang types the initializer using the
        -- explicit prefix length or an empty first extent. Only the
        -- pointee type determines the shape of each allocated row.
        let init ← match rest with
          | [] => do
            if let .record _ := base.arrayShape.1 then s.reject j "missing class array initializer"
            pure none
          | [x] => do
            let e ← readExpr s idx depth true none x
            let .array item n := e.info.ty | s.reject x "expected an array initializer"
            unless item == base do s.reject x "new[] initializer element type mismatch"
            checkNewList s idx j x base n
            match base, e with
            | .record .., .recordArray .. | .array .., .recordArray .. => pure (some e)
            | .record .., _ | .array .., _ => s.reject x "expected class or row initializers"
            | _, .initList .. => pure (some e)
            | _, _ => s.reject x "expected scalar array initializers"
          | _ => s.reject j "unsupported new[] initializer"
        return .newObj i (some bound) init
      if let .record _ := base then
        let [init] := xs | s.reject j "expected a record initializer"
        let e ← sub init
        unless directConstruction e do s.reject j "expected direct record construction"
        return .newObj i none (some e)
      let init ← match xs with
        | [] => pure none
        | [x] => pure (some (← sub x))
        | _ => s.reject j "unsupported new initializer"
      return .newObj i none init
    | "CXXDeleteExpr", [x] =>
      let obj ← sub x
      return .deleteObj i (flag j "isArray") obj
    | _, _ => s.reject j "unsupported expression"

def exprAt (s : Source) (idx : Index) (depth : Nat) (j : Json) : Check Expr :=
  readExpr s idx depth false none j

/-- Clang can omit ExprWithCleanups for trivially destructible class objects.
    Their storage still expires at the end of the *enclosing* full-expression.
    Never introduce this boundary while recursively translating operands. -/
private def mayMaterialize (idx : Index) : Nat → Json → Bool
  | 0, _ => true
  | n + 1, j =>
    ["CXXConstructExpr", "CXXTemporaryObjectExpr", "MaterializeTemporaryExpr", "ExprWithCleanups"].contains (kind j) ||
    (idx.linkedHeader && kind j == "CXXMemberCallExpr" && str j "valueCategory" == "prvalue" &&
      idx.records.contains (qual j)) ||
    (kind j == "CXXDefaultInitExpr" && (children j).isEmpty) ||
    ((aggregateForm? j).isSome && idx.records.contains (qual j)) ||
    (children j ++ filler j).any (mayMaterialize idx n)

def fullExpr (s : Source) (idx : Index) (j : Json) (directResult : Bool)
    (site : Option Binding.Site := none) : Check Expr := do
  let e ← readExpr s idx 512 false site j
  if let .cleanup .. := e then return e
  let direct := directResult &&
    (["CXXConstructExpr", "CXXTemporaryObjectExpr"].contains (kind j) || (aggregateForm? j).isSome)
  let roots := if direct then children j ++ filler j else [j]
  if roots.any (mayMaterialize idx 512) then return .cleanup e.info e
  return e

def expr (s : Source) (idx : Index) (j : Json) := fullExpr s idx j false

end Theseus.Frontend
