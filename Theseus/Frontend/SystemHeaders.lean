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
    if keep file then roots := roots.push (file, ← Json.parse (← string bytes cursor i))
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

/-- Project the compiler's actual trivial boolean tag classes. Their static
    value, conversion and call operators are outside the projection. -/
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
        tags := tags.push (record.setObjVal! "inner" (.arr constructors.toArray))
  return tags.toList

private def variables : Nat → Json → Check (List String × List String)
  | 0, _ => throw "System reference nesting limit"
  | n+1, j => do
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
