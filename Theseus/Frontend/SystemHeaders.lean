import Theseus.Frontend.Types

/-! Read only the modeled parts of system headers from a Clang dump.
System roots can contain duplicate JSON keys in unused implementation
subtrees. Keep every user declaration, including globals and attributes,
and parse all selected trees strictly. -/

namespace Theseus.Frontend.SystemHeaders
open Lean (Json)

private def string (bytes : ByteArray) (a b : Nat) : Check String := do
  let some text := String.fromUTF8? (bytes.extract a b)
    | throw "Invalid UTF-8 in root declaration"
  return text

open Std.Internal.Parsec Std.Internal.Parsec.String in
/-- Clang 22's JSONNodeDumper emits a duplicate `"type"` key inside
    `UsingType` AST nodes (e.g., `std::uint32_t` in C++20 concepts).
    Parse strictly first; only fall back to permitting a duplicate `"type"`
    key inside a `"kind": "UsingType"` object. -/
private partial def parseClangValue : Parser Json := do
  let c ← peek!
  if c == '{' then
    skip
    ws
    let mut obj : Std.TreeMap.Raw String Json compare := ∅
    let next ← peek!
    if next == '}' then
      skip
      ws
      return Json.obj obj
    repeat
      skipChar '"'
      let k ← Lean.Json.Parser.str
      ws
      skipChar ':'
      ws
      let v ← parseClangValue
      if obj.contains k then
        unless k == "type" && obj.get? "kind" == some (.str "UsingType") do
          fail s!"duplicate object key \"{k}\""
      obj := obj.insert k v
      let sep ← peek!
      if sep == ',' then
        skip
        ws
      else if sep == '}' then
        skip
        ws
        break
      else
        fail s!"unexpected character '{sep}' in JSON object"
    return Json.obj obj
  else if c == '[' then
    skip
    ws
    let mut arr := #[]
    let next ← peek!
    if next == ']' then
      skip
      ws
      return Json.arr arr
    repeat
      let v ← parseClangValue
      arr := arr.push v
      let sep ← peek!
      if sep == ',' then
        skip
        ws
      else if sep == ']' then
        skip
        ws
        break
      else
        fail s!"unexpected character '{sep}' in JSON array"
    return Json.arr arr
  else if c == '"' then
    skip
    let s ← Lean.Json.Parser.str
    ws
    return Json.str s
  else if c == 't' then
    skipString "true"
    ws
    return Json.bool true
  else if c == 'f' then
    skipString "false"
    ws
    return Json.bool false
  else if c == 'n' then
    skipString "null"
    ws
    return Json.null
  else
    let n ← Lean.Json.Parser.num
    ws
    return Json.num n

private def parseClangRoot (text : String) : Check Json :=
  match Json.parse text with
  | .ok j => .ok j
  | .error e =>
    if e.contains "duplicate object key \"type\"" then
      let p : Std.Internal.Parsec.String.Parser Json := do
        Std.Internal.Parsec.String.ws
        let v ← parseClangValue
        Std.Internal.Parsec.eof
        return v
      p.run text
    else .error e

private def rootOrigin (bytes : ByteArray) (a b : Nat) : Check Json := do
  let endPos := min (a + 4096) b
  let some first := ([0, 1, 2, 3] : List Nat).findSome? fun n =>
    String.fromUTF8? (bytes.extract a (endPos-n))
    | throw "Invalid UTF-8 in root location"
  let parts := first.splitOn ",\n      \"range\":"
  unless parts.length ≥ 2 do throw "Missing Clang root location"
  Json.parse (parts.headD "" ++ "}")

/-- Use Clang's root indentation to locate declarations without building
    the multi-megabyte system AST. An escaped newline in a quoted token
    does not have the byte sequence of a root separator. -/
def roots (output : String) (keep : String → Bool) : Check (List (String × Json)) := do
  let bytes := output.toUTF8
  let start := "\n  \"inner\": [\n    "
  let head :: _ :: _ := (output.take 512).toString.splitOn start
    | throw "Unexpected Clang root list"
  unless kind (← Json.parse (head ++ "\"inner\": []}")) == "TranslationUnitDecl" do
    throw "Expected a Clang translation unit"
  let mut cursor := head.utf8ByteSize + start.utf8ByteSize
  let mut file := ""
  let mut roots := #[]
  let mut finished := false
  let mut i := cursor
  for _ in [:bytes.size] do
    let some n := bytes.findIdx? (· == 125) i | break
    i := n+1
    unless bytes[n-5]? == some 10 && bytes[n-4]? == some 32 && bytes[n-3]? == some 32 &&
        bytes[n-2]? == some 32 && bytes[n-1]? == some 32 do continue
    let origin ← rootOrigin bytes cursor i
    let path := str (position origin) "file"
    if !path.isEmpty then file := path
    if keep file then roots := roots.push (file, ← parseClangRoot (← string bytes cursor i))
    if bytes[i]? == some 44 then
      unless (← string bytes i (i+7)) == ",\n    {" do throw "Unexpected Clang root separator"
      cursor := i+6
    else
      unless (← string bytes i bytes.size).trimAsciiEnd == "\n  ]\n}" do
        throw "Unexpected Clang root list end"
      finished := true
      break
  unless finished do throw "Incomplete Clang root list"
  return roots.toList

private def stdNamespaces (root : Json) : List Json :=
  let decls := if kind root == "LinkageSpecDecl" then children root else [root]
  decls.filter (fun j => kind j == "NamespaceDecl" && str j "name" == "std")

private def assertionType :=
  "void (const char *, const char *, unsigned int, const char *) __attribute__((noreturn)) noexcept(true)"

/-- The glibc C declaration selected through <cassert>. The system file
    and ID must agree with the failing call at the macro expansion site. -/
def assertionDecl? (path : String) (root : Json) : Option Json := do
  guard (kind root == "LinkageSpecDecl" && str root "language" == "C")
  let [decl] := (children root).filter fun d =>
    kind d == "FunctionDecl" && str d "name" == "__assert_fail" | none
  guard (qual decl == assertionType && str decl "mangledName" == "__assert_fail" &&
    str decl "storageClass" == "extern" && !(str decl "id").isEmpty &&
    !(children decl).any (fun d => kind d == "CompoundStmt"))
  return Json.mkObj [("kind", .str "CheckedAssertion"), ("name", field decl "name"),
    ("id", field decl "id"), ("type", field decl "type"), ("assertionOrigin", .str path)]

private def stringLiteral (x : Json) : Bool :=
  kind x == "StringLiteral" && (children x).isEmpty && (qual x).startsWith "const char["

private def metadata (args : List Json) : Bool := Id.run do
  let [test, file, line, name] := args | return false
  unless [test, name].all (fun x => kind x == "ImplicitCastExpr" &&
      str x "castKind" == "ArrayToPointerDecay" && qual x == "const char *") &&
      [file, line].all (fun x => kind x == "SourceLocExpr" && (children x).isEmpty) &&
      qual file == "const char *" && qual line == "unsigned int" do return false
  let [text] := children test | return false
  let [op] := children name | return false
  let [pre] := children op | return false
  let [fn] := children pre | return false
  return stringLiteral text && stringLiteral fn &&
    kind op == "UnaryOperator" && str op "opcode" == "__extension__" &&
    kind pre == "PredefinedExpr" && str pre "name" == "__PRETTY_FUNCTION__"

/-- Only the failing branch is projected. Its four diagnostic arguments
    must all be inert. The test expression and conditional stay intact. -/
def assertionFailure (idx : Index) (j f : Json) (args : List Json) : Bool := Id.run do
  if idx.assertions.isEmpty then return false
  let [ref] := children f | return false
  let d := field ref "referencedDecl"
  let some path := idx.assertions.lookup (str d "id") | return false
  let beginPos := field (field j "range") "begin"
  return kind f == "ImplicitCastExpr" && str f "castKind" == "FunctionToPointerDecay" &&
    kind ref == "DeclRefExpr" && kind d == "FunctionDecl" &&
    str d "name" == "__assert_fail" && qual d == assertionType &&
    str (field beginPos "spellingLoc") "file" == path &&
    !(field beginPos "expansionLoc").isNull && qual j == "void" &&
    str j "valueCategory" == "prvalue" && metadata args

/-- Clang treats std::move as a builtin here. It materializes the concrete
    declaration and attributes, but omits the body. Record IDs only for
    the reference-preserving single-argument specializations in move.h.
    An unqualified user function with the same name is an ordinary call. -/
def moveGroup? (root : Json) : Option Json := do
  let templates := (stdNamespaces root).flatMap fun ns =>
    (children ns).filter fun t => kind t == "FunctionTemplateDecl" && str t "name" == "move"
  guard !templates.isEmpty
  let moves := templates.flatMap fun t => (children t).filterMap fun j => do
    let arg :: param :: attrs := children j | none
    guard (kind j == "FunctionDecl" && flag j "isUsed" && flag j "constexpr" &&
      str j "name" == "move" && (str j "mangledName").startsWith "_ZSt4moveI" &&
      kind arg == "TemplateArgument" && kind param == "ParmVarDecl" &&
      (qual param).endsWith "&" && (qual j).startsWith "typename std::remove_reference<" &&
      (qual j).endsWith ("::type &&(" ++ qual param ++ ") noexcept") &&
      ["BuiltinAttr", "NoThrowAttr", "ConstAttr"].all (fun a => attrs.any (fun m =>
        kind m == a && flag m "implicit")) &&
      attrs.all (fun m => (kind m).endsWith "Attr"))
    return Json.mkObj [("id", field j "id"), ("type", field j "type")]
  return Json.mkObj [("kind", .str "CheckedMoves"), ("name", .str "std::move"),
    ("inner", .arr moves.toArray)]

/-- Check the actual instantiated static member before using its value
    in a computed exception specification. -/
private def trueValue (j : Json) : Bool := Id.run do
  let [v] := (children j).filter (fun d => str d "name" == "value") | return false
  let [subst] := children v | return false
  let [param, lit] := children subst | return false
  return kind v == "VarDecl" && str v "storageClass" == "static" &&
    flag v "constexpr" && qual v == "const bool" &&
    kind subst == "SubstNonTypeTemplateParmExpr" && qual subst == "bool" &&
    kind param == "NonTypeTemplateParmDecl" &&
    kind lit == "CXXBoolLiteralExpr" && qual lit == "bool" && flag lit "value"

/-- Project the compiler's actual trivial boolean tag classes. Their
    conversion and call operators are outside the projection. -/
def boolTags (s : Source) (root : Json) : Check (List Json) := do
  let mut tags := #[]
  for ns in stdNamespaces root do
    for t in children ns do
      unless kind t == "ClassTemplateDecl" && str t "name" == "integral_constant" do continue
      for j in children t do
        unless kind j == "ClassTemplateSpecializationDecl" && flag j "completeDefinition" do continue
        let [ty, v] := (children j).filter (fun d => kind d == "TemplateArgument")
          | s.reject j "expected a standard integral_constant specialization"
        if qual ty != "bool" then continue
        let some n := (field v "value").getInt?.toOption
          | s.reject j "expected a boolean template argument"
        let shape := field j "definitionData"
        unless [0,1,-1].contains n && flag shape "isTrivial" && flag shape "isEmpty" &&
            flag shape "isTriviallyCopyable" && (field j "bases").isNull &&
            !(children j).any (fun m => kind m == "FieldDecl") do
          s.reject j "expected an empty trivial standard boolean tag"
        let name := if n == 0 then "std::integral_constant<bool, false>"
          else "std::integral_constant<bool, true>"
        let constructors := (children j).filter (fun m => flag m "isImplicit" &&
          ["CXXConstructorDecl", "CXXDestructorDecl"].contains (kind m))
        let record := (j.setObjVal! "kind" (.str "CXXRecordDecl")).setObjVal! "name" (.str name)
        let record := record.setObjVal! "checkedEmptyTag" (.bool true)
        let record := record.setObjVal! "checkedTrueValue" (.bool (n != 0 && trueValue j))
        tags := tags.push (record.setObjVal! "inner" (.arr constructors.toArray))
  return tags.toList

/-- Only a fundamental scalar specialization with the indicated single
    public base and no member hiding the inherited value. -/
private def assignmentTrait? (name : String) (j : Json) : Option Json := do
  guard (kind j == "ClassTemplateSpecializationDecl" && str j "name" == name &&
    flag j "completeDefinition" && flag (field j "definitionData") "isEmpty")
  let some #[base] := (field j "bases").getArr?.toOption | none
  guard (str base "access" == "public" && qual base == "std::integral_constant<bool, true>")
  let arg :: other := children j | none
  let [ty] := children arg | none
  guard (kind arg == "TemplateArgument" && kind ty == "BuiltinType" && qual ty == qual arg &&
    ["bool", "int", "unsigned int", "long", "unsigned long", "float", "double"].contains (qual ty) &&
    other.all (fun d => kind d == "StaticAssertDecl" ||
      (kind d == "CXXRecordDecl" && flag d "isImplicit" && str d "name" == name)))
  return Json.mkObj [("name", .str ("std::" ++ name ++ "<" ++ qual ty ++ ">"))]

def assignmentGroups (root : Json) : List Json :=
  (stdNamespaces root).flatMap fun ns => (children ns).filterMap fun t => do
    let name := str t "name"
    guard (kind t == "ClassTemplateDecl" &&
      ["is_nothrow_copy_assignable", "is_nothrow_move_assignable"].contains name)
    let traits := (children t).filterMap (assignmentTrait? name)
    return Json.mkObj [("kind", .str "CheckedAssignmentTraits"), ("name", .str ("std::" ++ name)),
      ("inner", .arr traits.toArray)]

/-- The function type prints a qualified trait without an expression
    tree. Exclude user names that could redirect that lookup. -/
def shadowsStd : Nat → Json → Bool
  | 0, _ => true
  | n+1, j =>
    let name := str j "name"
    ((kind j).endsWith "Decl" && (name == "std" || name.endsWith "::std")) ||
      (children j ++ filler j).any (shadowsStd n)

/-- Recognize direct calls to standard library memcpy(void*, const void*, size_t)
    whose pointer arguments undergo standard implicit BitCast conversions to
    void* / const void*, preserving the underlying typed pointers for the
    modeled LP64 little-endian builtin. -/
def memcpyCall? (f : Json) (args : List Json) : Option (Json × Json × Json) := do
  let [ref] := children f | none
  let d := field ref "referencedDecl"
  let sig := qual d
  guard (kind f == "ImplicitCastExpr" && str f "castKind" == "FunctionToPointerDecay" &&
    kind ref == "DeclRefExpr" && kind d == "FunctionDecl" && str d "name" == "memcpy" &&
    (sig == "void *(void *, const void *, size_t)" ||
     sig == "void *(void *, const void *, unsigned long)"))
  let [dst, src, count] := args | none
  guard (kind dst == "ImplicitCastExpr" && str dst "castKind" == "BitCast" && qual dst == "void *")
  guard (kind src == "ImplicitCastExpr" && str src "castKind" == "BitCast" &&
    (qual src == "const void *" || qual src == "void *"))
  let [dstInner] := children dst | none
  let [srcInner] := children src | none
  return (dstInner, srcInner, count)

private def variables : Nat → Json → Check (List String × List String)
  | 0, _ => throw "System reference nesting limit"
  | n+1, j => do
    if kind j == "StaticAssertDecl" then return ([], [])
    let nested ← (children j ++ filler j).mapM (variables n)
    let defs := nested.flatMap Prod.fst
    let refs := nested.flatMap Prod.snd
    if kind j == "VarDecl" then return (str j "id" :: defs, refs)
    let ref := field j "referencedDecl"
    if kind j == "DeclRefExpr" && kind ref == "VarDecl" then
      return (defs, str ref "id" :: refs)
    return (defs, refs)

/-- An unmodeled static data member cannot silently become a local read. -/
def checkVariables (s : Source) (j : Json) : Check Unit := do
  let (vars, refs) ← variables 1024 j
  unless refs.all vars.contains do s.reject j "unmodeled external variable"

end Theseus.Frontend.SystemHeaders
