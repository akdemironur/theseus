import Lean.Data.Json

/-! Clang is used for elaboration only. Nothing from the input is linked or executed. -/
namespace Theseus.Frontend
open Lean (Json)

abbrev Check := Except String

def field (j : Json) (key : String) := j.getObjValD key

def str (j : Json) (key : String) : String :=
  (field j key).getStr?.toOption.getD ""

def flag (j : Json) (key : String) : Bool :=
  (field j key).getBool?.toOption.getD false

def kind (j : Json) := str j "kind"

def children (j : Json) : List Json :=
  -- An inferred analysis result accompanies a throw-only function in Clang
  -- 22. Its body supplies all effects. Clang checks override/final constraints.
  -- WarnUnusedResultAttr ([[nodiscard]]) and AlwaysInlineAttr are compile-time
  -- diagnostic/inlining attributes with no abstract-machine runtime effect.
  -- The virtual slot map is computed from method signatures and base classes.
  ((field j "inner").getArr?.toOption.getD #[]).toList.filter fun x =>
    !(kind x == "InferredNoReturnAttr" && flag x "implicit") &&
    kind x != "OverrideAttr" && kind x != "FinalAttr" &&
    kind x != "WarnUnusedResultAttr" && kind x != "AlwaysInlineAttr"

def qual (j : Json) : String :=
  let t := field j "type"
  (field t "desugaredQualType").getStr?.toOption.getD (str t "qualType")

structure Source where
  path : String
  bytes : ByteArray

/-- Clang elides repeated file/line fields in its JSON. Byte offsets remain absolute
    within the file, including for UTF-8 and CRLF. Prefer a macro's expansion site. -/
def position (j : Json) : Json :=
  let loc := field j "loc"
  let p := if loc.isNull then field (field j "range") "begin" else loc
  let expansion := field p "expansionLoc"
  if expansion.isNull then p else expansion

def Source.loc (s : Source) (j : Json) : String :=
  let p := position j
  let offset := (field p "offset").getNat?.toOption.getD 0
  let (line, col) := s.bytes.foldl (fun (line, col) byte =>
      if byte == 10 then (line + 1, 1) else (line, col + 1))
      (1, 1) 0 (min s.bytes.size offset)
  s!"{s.path}:{line}:{col}"

def Source.reject {α : Type} (s : Source) (j : Json) (msg : String) : Check α :=
  .error s!"{s.loc j}: {msg} ({kind j})"

/-- Check before filtering implicit nodes. For instance, #pragma pack creates
    an implicit MaxFieldAlignmentAttr with no offset. Point to its record. -/
def checkAttributes (s : Source) (decl : Json) : Check Unit := do
  if let some attr := (children decl).find? fun x => (kind x).endsWith "Attr" then
    let j := if (field (position attr) "offset").isNull then decl else attr
    s.reject j s!"unsupported declaration attribute {kind attr}"

def findClang : IO String := do
  if let some cmd ← IO.getEnv "CLANGXX" then return cmd
  let dirs := System.SearchPath.parse ((← IO.getEnv "PATH").getD "")
  for cmd in ["clang++", "clang++-23", "clang++-22", "clang++-21", "clang++-20",
              "clang++-19", "clang++-18", "clang++-17", "clang++-16"] do
    for dir in dirs do
      let path := dir / cmd
      if ← path.pathExists then return path.toString
  throw (IO.userError "cannot locate clang++, set CLANGXX to the compiler path")

private def directive (line : String) : String :=
  let text := ((line.splitOn "//").headD "").trimAscii.toString
  if text.startsWith "#" then (text.drop 1).trimAscii.toString else ""

private def includeLine (line : String) : Bool :=
  let d := directive line
  d.startsWith "include"

private def header (line : String) : String :=
  if includeLine line then ((directive line).drop 7).trimAscii.toString else ""

/-- Require an explicit <new> in the checked preamble, even when another
    allowed header happens to include the placement declarations. -/
def Source.includesNew (s : Source) : Bool :=
  (((String.fromUTF8? s.bytes).getD "").splitOn "\n").any (fun line => header line == "<new>")

private def validHeaderLine (line : String) : Bool :=
  if ((line.splitOn "//").headD "").trimAscii.isEmpty then true
  else ["<array>", "<atomic>", "<thread>", "<new>"].contains (header line)

/-- A filter for main loses user class declarations, and two Clang runs
    assign unrelated IDs to the fields and their uses. Only request a
    full header dump for records following a <new>-only preamble. -/
private def needsRecords (lines : List String) : Bool :=
  let first := (lines.find? fun line => !validHeaderLine line).getD ""
  let text := first.trimAscii.toString
  (text.startsWith "struct" || text.startsWith "class") &&
    lines.all (fun line => !includeLine line || header line == "<new>")

private def uncomment (text : String) : String :=
  String.intercalate "\n" ((text.splitOn "\n").map fun line => (line.splitOn "//").headD "")

/-- A block comment can contain // before a real directive. In that
    case check the original spelling conservatively. Exclude line splices
    as well, since a splice can join the two characters of a %: token. -/
private def hasDirective (body : String) : Bool :=
  let stripped := uncomment body
  let code := if stripped.contains "/*" then body else stripped
  code.contains "#" || code.contains "%:" ||
    (code.splitOn "\n").any (fun line => line.trimAsciiEnd.endsWith "\\")

/-- Clang may omit the source filename after the first declaration.
    Keep every explicit root from the input file and check the gaps between
    source ranges. This excludes globals, extra functions, preprocessing
    directives and declarations hidden by header filtering. -/
private def recordUnit (s : Source) (absolute output : String) : Check Json := do
  let ast ← Json.parse output
  let decls := (children ast).filter fun j =>
    !flag j "isImplicit" && (field (position j) "includedFrom").isNull
  let mut cursor := 0
  let mut foundMain := false
  for j in decls do
    let file := str (position j) "file"
    unless file == absolute || (cursor > 0 && file.isEmpty) do
      s.reject j "expected a declaration in the input file"
    let main := kind j == "FunctionDecl" && str j "name" == "main"
    let record := kind j == "CXXRecordDecl" && flag j "completeDefinition" &&
      ["struct", "class"].contains (str j "tagUsed") && !(str j "name").isEmpty
    unless !foundMain && (record || main) do s.reject j "expected a class definition or main"
    let range := field j "range"
    let some a := (field (field range "begin") "offset").getNat?.toOption
      | s.reject j "missing declaration start"
    let some b := (field (field range "end") "offset").getNat?.toOption
      | s.reject j "missing declaration end"
    unless cursor ≤ a && a ≤ b && s.bytes[b]? == some '}'.toUInt8 do
      s.reject j "expected non-overlapping definitions ending in '}'"
    let some gap := String.fromUTF8? (s.bytes.extract cursor a) | s.reject j "invalid source gap"
    if cursor == 0 then
      unless (gap.splitOn "\n").all validHeaderLine && s.includesNew do
        s.reject j "expected only <new> before class definitions"
    else unless (uncomment gap).trimAscii == ";" do
      s.reject j "extra declarations or directives in standard-header input"
    let some body := String.fromUTF8? (s.bytes.extract a (b+1)) | s.reject j "invalid definition"
    if hasDirective body then s.reject j "extra declarations or directives in standard-header input"
    cursor := b+1
    foundMain := main
  unless foundMain do throw s!"{s.path}:1:1: expected a definition of main after class definitions"
  let some tail := String.fromUTF8? (s.bytes.extract cursor s.bytes.size)
    | throw s!"{s.path}:1:1: invalid source suffix"
  unless (uncomment tail).trimAscii.isEmpty do
    throw s!"{s.path}:1:1: extra declarations or directives in standard-header input"
  return Json.mkObj [("kind", .str "TranslationUnitDecl"), ("inner", .arr decls.toArray),
    ("standardHeaders", .bool true)]

/-- A filtered dump is a sequence of top-level JSON objects. The filter
    matches substrings, even in standard headers. Select exactly the user's
    main and check both sides of its source range so that filtering cannot
    silently hide another definition or a global initializer. -/
private def libraryUnit (s : Source) (absolute output : String) : Check Json := do
  let json ← Json.parse ("[" ++ output.replace "}\n{" "},{" ++ "]")
  let roots := (json.getArr?.toOption.getD #[]).toList
  let [main] := roots.filter (fun j =>
      kind j == "FunctionDecl" && str j "name" == "main" &&
      str (position j) "file" == absolute && (field (position j) "includedFrom").isNull)
    | throw s!"{s.path}:1:1: expected one definition of main with standard headers"
  let range := field main "range"
  let some a := (field (field range "begin") "offset").getNat?.toOption
    | s.reject main "missing source range for main"
  let some b := (field (field range "end") "offset").getNat?.toOption
    | s.reject main "missing source range for main"
  let some before := String.fromUTF8? (s.bytes.extract 0 a) | s.reject main "invalid preamble"
  let some after := String.fromUTF8? (s.bytes.extract (b+1) s.bytes.size) | s.reject main "invalid suffix"
  let some body := String.fromUTF8? (s.bytes.extract a (b+1)) | s.reject main "invalid function"
  for (line, n) in (before.splitOn "\n").zipIdx do
    unless validHeaderLine line do
      throw s!"{s.path}:{n+1}:1: expected only <array>, <atomic>, <thread> or <new> includes before main"
  unless (uncomment after).trimAscii.isEmpty && !hasDirective body do
    s.reject main "extra declarations or directives in standard-header input"
  return Json.mkObj [("kind", .str "TranslationUnitDecl"), ("inner", .arr #[main]),
    ("standardHeaders", .bool true)]

def readUnit (path : String) : IO (Check (Source × Json)) := do
  try
    let src : Source := ⟨path, ← IO.FS.readBinFile path⟩
    let absolute ← IO.FS.realPath path
    let lines := ((String.fromUTF8? src.bytes).getD "").splitOn "\n"
    let headers := lines.any includeLine
    let records := headers && needsRecords lines
    let extra := if records then #["-pthread"]
      else if headers then #["-pthread", "-Xclang", "-ast-dump-filter=main"] else #[]
    let result ← IO.Process.output {
      cmd := ← findClang
      args := #["-x", "c++", "--target=x86_64-pc-linux-gnu", "-std=c++20",
        "-pedantic-errors", "-ffp-contract=off", "-fsyntax-only", "-fno-color-diagnostics",
        "-Xclang", "-ast-dump=json"] ++ extra ++ #["--", absolute.toString]
    }
    if result.exitCode != 0 then
      return .error s!"Clang rejected input: {result.stderr.trimAscii}"
    return do
      let ast ← if records then recordUnit src absolute.toString result.stdout
        else if headers then libraryUnit src absolute.toString result.stdout
        else Json.parse result.stdout
      unless kind ast == "TranslationUnitDecl" do
        throw s!"{path}:1:1: expected a Clang translation unit"
      return (src, ast)
  catch e =>
    return .error s!"{path}: {e}"

end Theseus.Frontend
