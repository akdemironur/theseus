import Theseus.Frontend.Aliases
import Theseus.Syntax

namespace Theseus.Frontend
open Lean (Json)

/-- Clang checks const access before translation. We reject casts that can
    remove const and never collapse volatile accesses into ordinary loads. -/
private def unqualify (name : String) : String :=
  let n := name.trimAscii.toString
  let n := if n.startsWith "const " then (n.drop 6).toString else n
  -- Clang prints a const pointer as "T *const", including when the
  -- qualification comes from accessing a pointer field through a const owner.
  if n.endsWith "*const" then (n.dropEnd 5).toString
  else if n.endsWith " const" then (n.dropEnd 6).toString else n

def filler (j : Json) := ((field j "array_filler").getArr?.toOption.getD #[]).toList

def aggregateForm? (j : Json) : Option AggregateForm :=
  match kind j with
  | "InitListExpr" => some .braces
  | "CXXParenListInitExpr" => some .parens
  | _ => none

/-- Remember the semantic suffix after the first omitted defaulted field.
    With the same explicit prefix, braces can supply an empty initializer
    list where parentheses instead value-initialize a nested class. -/
private def aggregateTails (names : List String) : Nat → Json →
    List ((String × AggregateForm × Nat) × List Json)
  | 0, _ => []
  | n + 1, j =>
    let xs := children j
    let tails := (xs ++ filler j).flatMap (aggregateTails names n)
    let owner := unqualify (qual j)
    match aggregateForm? j with
    | none => tails
    | some form =>
      if !names.contains owner then tails else
        let count := (xs.takeWhile fun x => kind x != "CXXDefaultInitExpr").length
        if count < xs.length then ((owner, form, count), xs.drop count) :: tails else tails

/-- Recognize both the parenthesized declarator in an explicit array
    reference and the unparenthesized form in a deduced `auto&` binding.
    A reference to a row pointer still has pointer type after this step. -/
def splitReference (name : String) : String × Bool :=
  let head := (name.splitOn "[").headD ""
  let suffix := (name.drop head.length).toString
  let target :=
    if head.endsWith "(&&)" then (head.dropEnd 4).toString
    else if head.endsWith "(&)" then (head.dropEnd 3).toString
    else if head.endsWith "(*&&)" then (head.dropEnd 5).toString ++ "(*)"
    else if head.endsWith "(*&)" then (head.dropEnd 4).toString ++ "(*)"
    else if head.endsWith "(*const &)" then (head.dropEnd 10).toString ++ "(*const)"
    else if head.endsWith "&&" then (head.dropEnd 2).toString
    else if head.endsWith "&" then (head.dropEnd 1).toString
    else head
  (target ++ suffix, target != head)

/-- Clang emits virtual flags on original declarations. An override need not
    spell either "virtual" or "override", so retain inherited signature keys. -/
structure ClassInfo where
  /-- Field identity and reference qualification in declaration order.
      A member expression by itself has already lost the latter. -/
  members : List (String × Bool) := []
  direct : List String := []
  virtualBases : List String := []
  virtuals : List (String × String) := []
  signatures : List (String × String) := []
  virtualDtor : Bool := false
  /-- Check the original field qualifications and types before erasure,
      after the complete record index is available. -/
  fields : List Json := []
  directResult : Bool := false
  simpleExceptionCopy : Bool := false
  /-- Includes an implicit destructor if a source call selected it. -/
  destructorId : Option String := none
  deriving Inhabited

def baseId (name : String) (isVirtual : Bool) : String :=
  (if isVirtual then "virtual:" else "base:") ++ name

def ClassInfo.slots (c : ClassInfo) : List Param :=
  let slot := fun (v : Bool) (n : String) => (⟨baseId n v, .record n, false⟩ : Param)
  c.virtualBases.map (slot true) ++ c.direct.map (slot false)

/-- Clang puts the extents of a returned pointer or reference to an array
    *after* the function declarator.
    In `int (*(int (*)[3]))[3]`, the final ")[3]" belongs to the result.
    Preserve the parameter list and trailing qualifiers for method matching. -/
def functionParts (m : Json) : String × String :=
  let sig := qual m
  let head := (sig.splitOn "(").headD ""
  let rest := (sig.drop head.length).toString
  let marker := ["(*", "(&", "(&&"].find? fun op => rest.startsWith (op ++ "(")
  if let some marker := marker.filter (fun _ => rest.endsWith "]") then
    let dims := (rest.splitOn ")[").getLast?.getD ""
    (head ++ marker ++ ")[" ++ dims, ((rest.drop marker.length).dropEnd (dims.length + 2)).toString)
  else (head, rest)

/-- Parameter types and the method's cv/ref qualifiers identify an overload.
    Top-level const of a by-value parameter is absent from the function type. -/
private def methodKey (m : Json) : String :=
  let params := (children m).filter (fun x => kind x == "ParmVarDecl")
  let args := params.map fun p =>
    let t := qual p
    if t.endsWith "*const" then (t.dropEnd 5).toString
    else if t.contains "*" || t.contains "&" then t else unqualify t
  let sig := ((functionParts m).2.splitOn " noexcept").headD ""
  let cvref := (sig.splitOn ")").getLast?.getD ""
  str m "name" ++ "(" ++ String.intercalate "," args ++ ")" ++ cvref

/-- Clang distinguishes an explicit `= delete` from a defaulted member
    defined as deleted, e.g. for an uninitializable reference field. -/
def deletedMember (m : Json) : Bool :=
  flag m "explicitlyDeleted" || str m "explicitlyDefaulted" == "deleted"

private def mentionsThis : Nat → Json → Bool
  | 0, _ => true
  | n+1, j => kind j == "CXXThisExpr" || (children j ++ filler j).any (mentionsThis n)

/-- Base definitions precede derived definitions in this single-unit fragment.
    Merge the virtual closures of direct bases from left to right, placing each
    virtual base after the bases needed to construct it. -/
private def classInfo (s : Source) (previous : List (String × ClassInfo)) (r : Json) :
    Check ClassInfo := do
  let fields := (children r).filter (fun f => kind f == "FieldDecl")
  let mut c : ClassInfo := {
    fields
    destructorId := ((children r).find? fun m =>
      kind m == "CXXDestructorDecl" && !deletedMember m).map (str · "id")
    members := fields.map fun f => (str f "id", (splitReference (qual f)).2) }
  for b in (field r "bases").getArr?.toOption.getD #[] do
    let target := qual b
    let some parent := previous.lookup target | s.reject r s!"unknown base class '{target}'"
    let virtual := flag b "isVirtual"
    let additions := parent.virtualBases ++ (if virtual then [target] else [])
    c := { c with
      direct := if virtual then c.direct else c.direct ++ [target]
      virtualBases := (c.virtualBases ++ additions).eraseDups
      virtualDtor := c.virtualDtor || parent.virtualDtor
      signatures := (c.signatures ++ parent.signatures).eraseDups }
  for m in children r do
    if kind m == "CXXDestructorDecl" && flag m "virtual" then c := {c with virtualDtor := true}
    if kind m != "CXXMethodDecl" || flag m "isImplicit" then continue
    let key := methodKey m
    let result := (functionParts m).1
    let matching := c.signatures.filter (·.1 == key)
    if !flag m "virtual" && matching.isEmpty then continue
    if matching.any (·.2 != result) then s.reject m "covariant virtual return"
    c := { c with virtuals := (key, str m "mangledName") :: c.virtuals,
                  signatures := ((key, result) :: c.signatures).eraseDups }
  -- N4861 [except.throw]/5 also requires a hypothetical lvalue copy.
  -- Clang can accept a prvalue throw with a private or deleted copy.
  -- JSON "simple" is CXXRecordDecl::hasSimpleCopyConstructor. Requiring
  -- an implicit trivial const copy avoids inferring access or explicitness.
  let data := field r "definitionData"
  -- Restrict class-valued results to flat trivial transfers where a
  -- register temporary cannot change an observed constructor address.
  if !fields.isEmpty && flag data "isTriviallyCopyable" &&
      flag (field data "dtor") "trivial" && c.direct.isEmpty && c.virtualBases.isEmpty &&
      c.virtuals.isEmpty && !c.virtualDtor && c.members.all (fun (_, ref) => !ref) &&
      !(children r).any (fun d => ["FieldDecl", "CXXConstructorDecl"].contains (kind d) &&
        mentionsThis 1024 d) then
    c := {c with directResult := true}
  let copy := field data "copyCtor"
  if c.direct.isEmpty && c.virtualBases.isEmpty && flag copy "simple" &&
      flag copy "hasConstParam" && flag copy "trivial" && !flag copy "userDeclared" &&
      !flag copy "defaultedIsDeleted" && !flag copy "needsOverloadResolution" &&
      !flag (field data "moveCtor") "userDeclared" && !flag (field data "moveAssign") "userDeclared" then
    c := { c with simpleExceptionCopy := true }
  return c

/-- A value-initialization may omit the generated constructor body. Keep the
    class's triviality evidence separate from the absence of a definition. -/
structure Constructor where
  name : String
  generatedDefault : Bool
  trivialDefault : Bool

/-- Resolve the exact declaration selected at each call, including a forward
    declaration followed by a definition and overloaded functions. -/
structure Index where
  names : List (String × String)
  definitions : List String
  specializations : List String
  constantFns : List String
  constantUses : List String
  testsConstant : Bool
  records : List String
  aggregates : List String
  classes : List (String × ClassInfo)
  withDefaults : List String
  nested : List String
  arrayOwners : List String
  tails : List ((String × AggregateForm × Nat) × List Json)
  constructors : List ((String × String) × Constructor)
  methods : List (String × String)
  /-- Union names stay out of ordinary record type lookup. Only a checked
      local declaration and direct member operations can use them. -/
  unions : List (String × List Param) := []
  standardHeaders : Bool := false
  /-- Verified empty standard tag types for unnamed by-value parameters. -/
  emptyTags : List String := []
  linkedHeader : Bool := false
  /-- Clang declaration ID and function type for checked std::move builtins. -/
  stdMoves : List (String × String) := []
  assertions : List (String × String) := []
  assignmentTraits : List String := []
  emptyClasses : List String := []
  hasOverlap : Bool := false
  pathSources : List (String × Source) := []
  aliases : Aliases.Map := []
  extending : Option String := none
  /-- Do not infer a missing lifetime annotation across a disputed
      class prvalue comma expression. -/
  commaResult : Bool := false
  initializingArray : Option Param := none
  /-- Exact type names indexed by declaration ID, before cv erasure.
      In main, include mutable automatic int and class objects and local
      lvalue references known to select only eligible objects of that type. -/
  reusableLocals : List (String × String) := []

/-- Scalar arrays follow the ordinary scalar default/zero initialization
    rules. Their generated copy and move bodies must still run elementwise. -/
def generatedBody (nested arrays : List String) (owner : String) (m : Json) : Bool :=
  (nested.contains owner || (arrays.contains owner &&
    (children m).any (fun x => kind x == "ParmVarDecl"))) &&
    (children m).any (fun x => kind x == "CompoundStmt")

/-- A constant, non-ODR read identifies a local whose initializer Clang
    established was constant. The optional value folded by Clang is ignored. -/
private def constantReads : Nat → Json → List String
  | 0, _ => []
  | n + 1, j =>
    let sub := (children j ++ filler j).flatMap (constantReads n)
    if kind j == "DeclRefExpr" && str j "nonOdrUseReason" == "constant" then
      str (field j "referencedDecl") "id" :: sub
    else sub

def constantBuiltin (j : Json) : Bool :=
  kind j == "DeclRefExpr" &&
  str (field j "referencedDecl") "name" == "__builtin_is_constant_evaluated"

private def observesConstant : Nat → Json → Bool
  | 0, _ => true
  | n + 1, j => constantBuiltin j || (children j ++ filler j).any (observesConstant n)

/-- Clang nests implicit specializations under FunctionTemplateDecl. Explicit
    specializations have a stub there and a complete top-level FunctionDecl.
    Only concrete declarations carry a mangled name. -/
def concreteDecls (s : Source) (decls : List Json) : Check (List Json) := do
  let mut out := []
  for j in decls do
    if kind j != "FunctionTemplateDecl" then
      out := j :: out
      continue
    checkAttributes s j
    for child in children j do
      match kind child with
      | "FunctionDecl" =>
        unless (str child "mangledName").isEmpty do out := child :: out
      | "TemplateTypeParmDecl" | "NonTypeTemplateParmDecl" =>
        if flag child "isParameterPack" then s.reject child "template parameter pack"
      | _ => s.reject child "unsupported function template parameter or constraint"
  return out.reverse

private def unionFields (s : Source) (r : Json) : Check (List Param) := do
  let error := "union requires named int or unsigned int fields without initializers"
  let members := (children r).filter fun m => !flag m "isImplicit"
  if (str r "name").isEmpty || members.isEmpty then s.reject r error
  members.mapM fun m => do
    checkAttributes s m
    unless kind m == "FieldDecl" && !(str m "name").isEmpty && !(str m "id").isEmpty &&
        !flag m "isBitfield" && !flag m "mutable" && !flag m "hasInClassInitializer" &&
        (children m).isEmpty do s.reject m error
    let ty ← match str (field m "type") "qualType" with
      | "int" => pure Ty.int
      | "unsigned int" => pure Ty.uint
      | _ => s.reject m error
    return ⟨str m "id", ty, false⟩

/-- Clang can abbreviate a class type relative to the declaring namespace.
    Only accept a spelling that identifies exactly one complete record. -/
private def recordName? (names : List String) (name : String) : Option String :=
  match names.filter (fun n => n == name || n.endsWith ("::" ++ name)) with
  | [n] => some n
  | _ => none

def makeIndex (s : Source) (decls : List Json) : Check Index := do
  let fs := decls.filter fun j => kind j == "FunctionDecl"
  let defs := fs.filter fun j => (children j).any fun x => kind x == "CompoundStmt"
  let defsOfClasses := decls.filter fun j => kind j == "CXXRecordDecl" && flag j "completeDefinition"
  let (unionDecls, records) := defsOfClasses.partition (fun j => str j "tagUsed" == "union")
  let unions ← unionDecls.mapM fun r => do pure (str r "name", ← unionFields s r)
  let names := records.map (str · "name")
  let emptyClasses := records.filterMap fun r =>
    let data := field r "definitionData"
    if flag data "isTrivial" && flag data "isTriviallyCopyable" &&
        flag data "isEmpty" && flag data "isStandardLayout" && (field r "bases").isNull &&
        !(children r).any (fun d => kind d == "FieldDecl") then some (str r "name")
    else none
  let spellings := (names ++ records.filterMap Aliases.spelling?).eraseDups
  let aggregates := records.filterMap fun r =>
    if flag (field r "definitionData") "isAggregate" then some (str r "name") else none
  let mut classes := []
  for r in records do
    classes := (str r "name", ← classInfo s classes r) :: classes
  let nested := records.filterMap fun r =>
    if !(field r "bases").isNull ||
        (children r).any (fun f => kind f == "FieldDecl" &&
          (recordName? spellings (unqualify (((qual f).splitOn "[").headD ""))).isSome)
    then some (str r "name") else none
  let arrayOwners := records.filterMap fun r =>
    if (children r).any (fun f => kind f == "FieldDecl" && (qual f).endsWith "]" &&
        !(qual f).contains "(" && !(qual f).contains "&") then
      some (str r "name") else none
  let constructors := records.flatMap fun r =>
    let dc := field (field r "definitionData") "defaultCtor"
    (children r).filterMap fun m =>
      if kind m != "CXXConstructorDecl" || deletedMember m then none
      else
        let generated := flag m "isImplicit" || str m "explicitlyDefaulted" == "default"
        let generatedDefault := generated && !flag dc "userProvided" &&
          !(children m).any (fun x => kind x == "ParmVarDecl")
        let translated := generatedBody nested arrayOwners (str r "name") m
        let impl := if generated && !translated then "" else str m "mangledName"
        let target : Constructor := ⟨impl, generatedDefault, flag dc "trivial"⟩
        some ((str r "name", qual m), target)
  let methods := records.flatMap fun r =>
    (children r).filterMap fun m =>
      if kind m == "CXXMethodDecl" && !flag m "isImplicit" && !deletedMember m then
        some (str m "id", str m "mangledName")
      else none
  return {
    names := fs.map fun j => (str j "id", str j "mangledName")
    definitions := defs.map fun j => str j "mangledName"
    specializations := fs.filterMap fun j =>
      if (children j).any (fun x => kind x == "TemplateArgument") then
        some (str j "mangledName") else none
    constantFns := (defs.filter (flag · "constexpr")).map (str · "mangledName")
    constantUses := decls.flatMap (constantReads 1024)
    testsConstant := decls.any (observesConstant 1024)
    records := names
    emptyClasses
    aliases := records.flatMap Aliases.global
    aggregates
    classes
    nested, arrayOwners
    tails := if aggregates.isEmpty then [] else decls.flatMap (aggregateTails aggregates 1024)
    withDefaults := records.filterMap fun j =>
      if (children j).any (flag · "hasInClassInitializer") then some (str j "name") else none
    constructors, methods, unions }

def defaultName (name : String) := "default." ++ name

/-- Prefix forms only. The comparison expressions have a separate
    restriction on receiver evaluation in the expression reader. -/
def linkedOperator (name : String) (arity : Nat) : Bool :=
  name == "operator()" ||
  (arity == 0 && ["operator*", "operator++", "operator--"].contains name) ||
  (arity == 1 && ["operator==", "operator!=", "operator="].contains name)

def stdArraySize (idx : Index) (t : String) : Option Nat := do
  let t := unqualify t
  guard (idx.standardHeaders && t.startsWith "std::array<int, " && t.endsWith ">")
  let n ← ((t.drop "std::array<int, ".length).dropEnd 1).toString.toNat?
  guard (n > 0)
  return n

private def readType (s : Source) (idx : Index) (j : Json) : Nat → Bool → String → Check Ty
  | 0, _, _ => s.reject j "type nesting limit"
  | depth + 1, newArray, name => do
    let name := unqualify name
    match name with
    | "unsigned char" | "uint8_t" | "std::uint8_t" => return .uchar
    | "int" | "int32_t" | "std::int32_t" => return .int
    | "unsigned int" | "uint32_t" | "std::uint32_t" => return .uint
    | "bool" => return .bool
    | "long" | "long long" | "int64_t" | "std::int64_t" | "ptrdiff_t" | "std::ptrdiff_t" => return .long
    | "unsigned long" | "unsigned long long" | "uint64_t" | "std::uint64_t"
    | "size_t" | "std::size_t" | "__size_t" => return .ulong
    | "float" => return .float32
    | "double" => return .float64
    | "void" => return .void
    | _ =>
      let target ← Aliases.resolve s idx.aliases j name
      if target != name then return ← readType s idx j depth false target
      if let some n := stdArraySize idx name then return .array .int n
      -- Under address-of, Clang can spell the pointee as the library's
      -- value_type alias even though operator[] itself is desugared to int.
      if idx.standardHeaders && name == "value_type" && kind j == "UnaryOperator" &&
          str j "opcode" == "&" && (children j).any (fun x =>
            kind x == "CXXOperatorCallExpr" && unqualify (qual x) == "int") then return .int
      if name.endsWith "*" then
        return .ptr (← readType s idx j depth false (name.dropEnd 1).toString)
      if name.endsWith "]" then
        let base :: dims := name.splitOn "[" | s.reject j "missing array element type"
        let ptr := base.endsWith "(*)" || base.endsWith "(*const)"
        let leaf := if ptr then (base.dropEnd (if base.endsWith "(*)" then 3 else 8)).toString else base
        if dims.isEmpty || dims.length + ptr.toNat > depth then s.reject j "array type nesting limit"
        let elem ← readType s idx j depth false leaf
        -- Only the immediate initializer of new[] can have an omitted
        -- or zero outer extent. The allocation count is a separate Expr.
        let mut ty := elem
        for (dim, axis) in dims.zipIdx.reverse do
          unless dim.endsWith "]" do s.reject j s!"unsupported type '{name}'"
          let dynamic := newArray && !ptr && axis == 0
          let len := (dim.dropEnd 1).toString
          let some n := if dynamic && len.isEmpty then some 0 else len.toNat?
            | s.reject j s!"unsupported type '{name}'"
          if n == 0 && !dynamic then s.reject j "expected positive array extents"
          ty := .array ty n
        return if ptr then .ptr ty else ty
      if let some owner := recordName? idx.records name then return .record owner
      s.reject j s!"unsupported type '{name}'"

def readTy (s : Source) (idx : Index) (j : Json) (depth : Nat) (name : String) : Check Ty :=
  readType s idx j depth false name

/-- A repeated initializer is a tree of row fillers, independent of the
    numerical extents. At a scalar row the empty list requests zeroes. -/
def arrayFill (loc : String) (ctor : Option Expr) : Ty → Expr
  | .array t n =>
    let i : Info := ⟨.array t n, .prvalue, loc⟩
    match t, ctor with
    | .array .., _ => .recordArray i [] (some (arrayFill loc ctor t))
    | _, some e => .recordArray i [] (some e)
    | _, none => .initList i []
  | t => .lit ⟨t, .prvalue, loc⟩ 0

def binding (s : Source) (idx : Index) (j : Json) : Check Param := do
  let (name, isRef) := splitReference (← Aliases.resolve s idx.aliases j (qual j))
  let ty ← readTy s idx j 32 name
  return ⟨str j "id", ty, isRef⟩

def checkExceptionClass (s : Source) (idx : Index) (j : Json) (name : String) : Check Unit := do
  let some cls := (idx.classes.lookup name).filter (·.simpleExceptionCopy)
    | s.reject j "expected a base-free exception class with a simple implicit trivial copy"
  for f in cls.fields do
    let p ← binding s idx f
    let scalar := match p.ty with
      | .record .. | .array .. | .void => false
      | _ => true
    unless scalar && !p.isRef do s.reject j "exception class requires scalar or pointer fields"

private def referredLocal : Nat → Json → Option Json
  | 0, _ => none
  | n + 1, j =>
    match kind j, children j with
    | "ParenExpr", [x] => referredLocal n x
    | "DeclRefExpr", [] => some (field j "referencedDecl")
    | _, _ => none

/-- A use inside `int a[][2]{{42},{a[0][0]}}` can still have type
    `int[][2]`. Only the declaration being initialized supplies its bound.
    The referenced declaration and all inner extents must agree. -/
private def completeArrayUse (s : Source) (idx : Index) (j : Json) (p : Param) : Check Ty := do
  let some decl := referredLocal 512 j | s.reject j "expected a direct use of the current array"
  let .array item _ := p.ty | s.reject j "expected an array declaration"
  let [leaf, dims] := (qual j).splitOn "[]" | s.reject j "expected an omitted outer array bound"
  unless kind decl == "VarDecl" && str decl "id" == p.id && !leaf.contains "[" &&
      (← readTy s idx j 32 (leaf ++ dims)) == item &&
      (← readTy s idx j 32 (qual decl)) == p.ty do
    s.reject j "inconsistent reference to an array with an inferred bound"
  return p.ty

def info (s : Source) (idx : Index) (j : Json) (newArray : Bool := false) : Check Info := do
  let cat ← match str j "valueCategory" with
    | "lvalue" => pure Cat.lvalue
    | "prvalue" => pure Cat.prvalue
    | "xvalue" => pure Cat.xvalue
    | _ => s.reject j "expected an expression with a value category"
  let ty ← if kind j == "CXXNullPtrLiteralExpr" then pure (.ptr .void)
    else if let some p := idx.initializingArray.filter (fun _ => !newArray && (qual j).contains "[]") then
      completeArrayUse s idx j p
    else readType s idx j 32 newArray (qual j)
  return ⟨ty, cat, s.loc j⟩

def callee (s : Source) (idx : Index) : Nat → Json → Check String
  | 0, j => s.reject j "callee nesting limit"
  | n + 1, j => do
    match kind j, children j with
    | "ImplicitCastExpr", [x] =>
      unless str j "castKind" == "FunctionToPointerDecay" do
        s.reject j "expected a direct call"
      callee s idx n x
    | "ParenExpr", [x] => callee s idx n x
    | "DeclRefExpr", [] =>
      let decl := field j "referencedDecl"
      let some name := idx.names.lookup (str decl "id")
        | s.reject j "expected a direct call"
      unless idx.definitions.contains name do
        s.reject j s!"no definition of '{str decl "name"}' in this translation unit"
      return name
    | _, _ => s.reject j "unsupported callee"

end Theseus.Frontend
