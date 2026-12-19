import Theseus.Frontend
import Theseus.Frontend.Specializations
import Theseus.Frontend.Selection

/-! Opt-in header-only translation units. Clang elaborates the header
independently and in the actual caller. Never splice the two inputs. -/
namespace Theseus.Frontend.Header
open Lean (Json)
open System

private def flags := #["-x", "c++", "--target=x86_64-pc-linux-gnu", "-std=c++20",
  "-pedantic-errors", "-ffp-contract=off", "-fno-color-diagnostics"]

structure File where
  absolute : String
  source : Source

structure UnitFiles where
  compiler : String
  roots : List String
  files : List File
  system : Bool

private def clang (compiler path : String) (roots : List String)
    (args : Array String) : IO String := do
  let out ← IO.Process.output {cmd := compiler, args := flags ++
    (roots.flatMap (fun root => ["-I", root])).toArray ++ args ++ #["--", path]}
  if out.exitCode != 0 then throw (IO.userError s!"Clang rejected input: {out.stderr.trimAscii}")
  return out.stdout

private def dependencies (compiler path : String) (roots : List String) (mode : String) :
    IO (List String) := do
  let text ← clang compiler path roots #[mode, "-MT", "theseus"]
  let some rest := (text.trimAscii.toString.dropPrefix? "theseus:")
    | throw (IO.userError "Malformed Clang dependency list")
  let paths := (rest.toString.replace "\\\n" " ").splitOn " " |>.filter (!·.isEmpty)
  unless paths.head? == some path && paths.all (fun dep =>
      dep.startsWith "/" && !(dep.toList.any (fun c => c.isWhitespace || "\\#$".contains c))) do
    throw (IO.userError "Expected absolute Clang dependencies without whitespace or Make escapes")
  return paths.eraseDups

private def below? (dir path : String) : Option String :=
  (path.dropPrefix? (dir ++ "/")).map (·.toString)

private def parentDir (path : String) : String :=
  ((FilePath.mk path).parent.getD ".").toString

/-- Use project-relative file names for project files. External test trees
    can relocate as a unit. Explicit roots preserve their search order. -/
private def label (cwd entry header : String) (roots : List String) (path : String) :
    IO String := do
  if let some name := below? cwd path then return name
  for (dir, name) in [(parentDir header, "@library"), (parentDir entry, "@source")] do
    if let some tail := below? dir path then return s!"{name}/{tail}"
  for (root, i) in roots.zipIdx do
    if let some tail := below? root path then return s!"@include{i}/{tail}"
  throw (IO.userError s!"Dependency outside source and include roots: {path}")

private def discover (compiler cwd entry header : String) (roots : List String) : IO UnitFiles := do
  let paths ← dependencies compiler entry roots "-MM"
  let all ← dependencies compiler entry roots "-M"
  let mut files := #[]
  for path in paths do
    let name ← label cwd entry header roots (← IO.FS.realPath path).toString
    if files.any (fun f : File => f.source.path == name) then
      throw (IO.userError s!"Multiple dependencies map to {name}")
    files := files.push ⟨path, ⟨name, ← IO.FS.readBinFile path⟩⟩
  return ⟨compiler, roots, files.toList, paths != all⟩

/-- Some system declarations (e.g. UsingType under libstdc++ postypes.h)
    contain repeated object keys in the Clang 22 dump. Read their root
    origins only. Parse *all* user roots with the ordinary strict parser.
    The system-header route is diagnostic only until those dependencies
    have explicit models. It must never return an executable. -/
private def userRoots (u : UnitFiles) (output : String) : Check (List Json) := do
  if !u.system then
    let ast ← Json.parse output
    unless kind ast == "TranslationUnitDecl" do throw "Expected a Clang translation unit"
    return children ast
  let [head, rest] := (output.split "\n  \"inner\": [\n    {").toList
    | throw "Unexpected Clang root list"
  unless kind (← Json.parse (head.toString ++ "\"inner\": []}")) == "TranslationUnitDecl" do
    throw "Expected a Clang translation unit"
  let some body := rest.trimAsciiEnd.dropSuffix? "\n    }\n  ]\n}"
    | throw "Unexpected Clang root list end"
  let mut last := ""
  let mut roots := #[]
  for item in body.split "\n    },\n    {" do
    let some pre := (item.split ",\n      \"range\":").first? | throw "Missing root location"
    let origin ← Json.parse ("{" ++ pre.toString ++ "}")
    let file := str (position origin) "file"
    if !file.isEmpty then last := file
    if u.files.any (·.absolute == last) then
      roots := roots.push (← Json.parse ("{" ++ item.toString ++ "}"))
  return roots.toList

/-- Clang resolves using declarations at each use. A UsingShadowDecl
    can contain a copy of the entire target tree, which must not become
    a second definition. Keep qualified class names and mangled functions.
    Anonymous namespaces lack a cross-unit declaration identity here. -/
private def expand (s : Source) (path : String) : Nat → String → Json → Check (List Json)
  | 0, _, j => s.reject j "namespace nesting limit"
  | depth + 1, scope, j => do
    let file := str (position j) "file"
    if !file.isEmpty && file != path then s.reject j "include inside a namespace"
    if flag j "isImplicit" then return []
    match kind j with
    | "NamespaceDecl" =>
      checkAttributes s j
      let name := str j "name"
      if name.isEmpty then s.reject j "anonymous namespace in linked header"
      return (← (children j).mapM (expand s path depth (scope ++ name ++ "::"))).flatten
    | "UsingDecl" | "UsingShadowDecl" | "NamespaceAliasDecl" =>
      checkAttributes s j
      return []
    | "ClassTemplateDecl" => Specializations.classes s scope j
    | "ClassTemplatePartialSpecializationDecl" => return []
    | "CXXRecordDecl" =>
      if (str j "name").isEmpty then s.reject j "anonymous class in linked header"
      return [j.setObjVal! "name" (.str (scope ++ str j "name"))]
    | _ => concreteDecls s [j]

private def declarations (u : UnitFiles) : IO (List (Source × Json)) := do
  let main :: _ := u.files | throw (IO.userError "Missing source file")
  let output ← clang u.compiler main.absolute u.roots #["-fsyntax-only", "-Xclang", "-ast-dump=json"]
  let roots ← IO.ofExcept (userRoots u output)
  let mut last := ""
  let mut decls := #[]
  for j in roots do
    let p := position j
    let file := str p "file"
    if !file.isEmpty then last := file
    if flag j "isImplicit" then continue
    let some item := u.files.find? (·.absolute == last) | do
      if u.system then continue
      throw (IO.userError s!"Unknown declaration origin '{last}'")
    unless (field p "includedFrom").isNull == (item.absolute == main.absolute) do
      throw (IO.userError s!"Inconsistent declaration origin '{last}'")
    for d in ← IO.ofExcept (expand item.source item.absolute 128 "" j) do
      decls := decls.push (item.source, d)
  return decls.toList

/-- Check Clang's full types before cv and reference qualification erasure.
    Its mangled names distinguish overloads and concrete specializations. -/
private def identity (j : Json) : List (String × String × String × String) :=
  let key := fun d => (kind d, str d "name", str d "mangledName", qual d)
  let members := (children j).filter fun m => !flag m "isImplicit" &&
    ["FieldDecl", "CXXConstructorDecl", "CXXDestructorDecl", "CXXMethodDecl"].contains (kind m)
  key j :: members.map key

private def readPart (idx : Index) (decls : List (Source × Json)) : Check Program := do
  let mut funcs := []
  let mut records := []
  for (s, j) in decls do
    checkAttributes s j
    match kind j with
    | "TypeAliasDecl" | "TypedefDecl" =>
      let _ ← readTy s idx j 32 (qual j)
    | "FunctionDecl" =>
      if let some fn ← readFunction s idx j then funcs := fn :: funcs
    | "CXXRecordDecl" =>
      if flag j "completeDefinition" && str j "tagUsed" != "union" then
        let (r, methods) ← readRecord s idx j
        records := r :: records
        funcs := methods ++ funcs
    | _ => s.reject j "unsupported header or client declaration"
  let constantFns := idx.constantFns.filter fun name => funcs.any (·.name == name)
  return {funcs := funcs.reverse, records := records.reverse, constantFns}

structure Translation where
  standalone : Program
  expected : Program
  library : Program
  program : Program
  files : List File
  options : String
  signatures : String

private def distinct (names : List String) := names.length == names.eraseDups.length

private def translate (root : Source) (defs : List (Source × Json))
    (client : Option Source) (unit : List (Source × Json)) (selected : Bool) :
    Check (Program × Program × Program × Program) := do
  let (caller, included) := unit.partition (fun d => client.any (·.path == d.1.path))
  for (s, j) in unit do
    if kind j == "CXXRecordDecl" && !flag j "completeDefinition" &&
        !(unit.any (fun (_, r) => kind r == "CXXRecordDecl" && flag r "completeDefinition" &&
          str r "name" == str j "name")) then
      s.reject j "incomplete record in a linked unit"
  let signature := fun (d : Source × Json) => (d.1.path, identity d.2)
  if selected then
    for (s, j) in included do
      let required := identity j
      let compatible := defs.any fun (origin, d) =>
        let offered := identity d
        s.path == origin.path && required.head? == offered.head? &&
          required.all offered.contains &&
          required.filter (·.1 == "FieldDecl") == offered.filter (·.1 == "FieldDecl")
      unless compatible do s.reject j "specialization absent or incompatible with selection"
  else unless defs.map signature == included.map signature do
    throw "Incompatible header declarations, signatures or field layout"
  let idx ← makeIndex root (defs.map Prod.snd)
  let standalone ← readPart idx defs
  if standalone.funcs.any (·.name == "main") then throw "A library cannot define main"
  if standalone.funcs.isEmpty && standalone.records.isEmpty then throw "No library definitions"
  let idx ← makeIndex (client.getD root) (unit.map Prod.snd)
  let library ← readPart idx included
  let extra ← readPart idx caller
  let expected ← if selected then Selection.restrict standalone library else pure standalone
  let linked := if selected then standalone else library
  let program : Program := {
    funcs := linked.funcs ++ extra.funcs
    records := linked.records ++ extra.records
    constantFns := linked.constantFns ++ extra.constantFns }
  unless distinct (program.funcs.map Func.name) && distinct (program.records.map Record.name) do
    throw "Conflicting definitions in linked program"
  if client.isSome && !extra.funcs.any (·.name == "main") then
    throw "Missing definition of main in client"
  return (standalone, expected, library, program)

private def checkIncludes (lib u : UnitFiles) : IO Unit := do
  let main :: _ := lib.files | throw (IO.userError "Missing library source")
  unless (u.files.drop 1).any (·.source.path == main.source.path) do
    throw (IO.userError "Client did not include the selected library")
  unless (u.files.drop 1).map (·.source.path) == lib.files.map (·.source.path) do
    throw (IO.userError "Client and library have different header dependencies")
  for (a, b) in (u.files.drop 1).zip lib.files do
    unless (← IO.FS.realPath a.absolute) == (← IO.FS.realPath b.absolute) &&
        a.source.bytes == b.source.bytes do
      throw (IO.userError "Header changed during import")

/-- Reject configuration changes before comparing concrete specializations.
    A selector and its clients include the header before other declarations. -/
private def preprocessing (u : UnitFiles) : IO String := do
  let main :: _ := u.files | throw (IO.userError "Missing input source")
  let text ← clang u.compiler main.absolute u.roots #["-E", "-P"]
  return text.trimAscii.toString ++ "\n"

def read (path : String) (link : Option String) (includes : List String)
    (instantiate : Option String) : IO Translation := do
  let compiler ← findClang
  let cwd := (← IO.currentDir).toString
  let entry := (← IO.FS.realPath path).toString
  let header := (← IO.FS.realPath (link.getD path)).toString
  let roots ← includes.mapM fun (root : String) => do
    let dir ← IO.FS.realPath root
    unless (← dir.isDir) && !dir.toString.toList.any Char.isWhitespace do
      throw (IO.userError s!"Invalid include root {root}")
    pure dir.toString
  let lib ← discover compiler cwd header header roots
  let main :: _ := lib.files | throw (IO.userError "Missing library source")
  let u ← if link.isSome then discover compiler cwd entry header roots else pure lib
  let source :: _ := u.files | throw (IO.userError "Missing entry source")
  if link.isSome then checkIncludes lib u
  let (defs, selectionFiles) ← match instantiate with
    | none => pure (← declarations lib, [])
    | some file => do
      let selector := (← IO.FS.realPath file).toString
      let chosen ← discover compiler cwd selector header roots
      checkIncludes lib chosen
      let selected :: _ := chosen.files | throw (IO.userError "Missing selector source")
      if u.files.any (·.source.path == selected.source.path) then
        throw (IO.userError "Expected separate instantiation source")
      let original ← preprocessing lib
      unless (← preprocessing chosen).startsWith original &&
          (← preprocessing u).startsWith original && chosen.system == lib.system do
        throw (IO.userError "Incompatible preprocessed header or selector configuration")
      let raw := (← declarations chosen).filter (fun (s, _) => s.path != selected.source.path)
      pure (← IO.ofExcept (Selection.renamed "a" raw), [selected])
  let unit ← if link.isSome then do
      let input ← declarations u
      if instantiate.isSome then IO.ofExcept (Selection.renamed "b" input) else pure input
    else pure defs
  let (standalone, expected, library, program) ← IO.ofExcept
    (translate main.source defs (link.map fun _ => source.source) unit instantiate.isSome)
  if lib.system || u.system then throw (IO.userError "Unmodeled system headers in library")
  let version ← IO.Process.output {cmd := compiler, args := #["--version"]}
  unless version.exitCode == 0 do throw (IO.userError "Clang version unavailable")
  let labels := roots.zipIdx.map fun (root, i) =>
    let localName := (FilePath.mk root).fileName.getD ""
    if root == cwd then "." else (below? cwd root).getD s!"@include{i}/{localName}"
  let options := (version.stdout.splitOn "\n").headD "" ++ "\n-- Flags " ++
    String.intercalate " " (flags.toList ++ labels.map ("-I" ++ ·))
  let signatures := reprStr (defs.map (fun d => (d.1.path, identity d.2)))
  let options := if instantiate.isSome then options ++ " --instantiate " ++
      (selectionFiles.head?.map (·.source.path)).getD "" else options
  return {standalone, expected, library, program, files := u.files ++ selectionFiles, options, signatures}

end Theseus.Frontend.Header
