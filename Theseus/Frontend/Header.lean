import Theseus.Frontend
import Theseus.Frontend.Specializations
import Theseus.Frontend.Selection
import Theseus.Frontend.SystemHeaders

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
  system : List File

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

/-- Restrict direct dependencies on system facilities. Headers opened by
    a supported system header are its implementation details. The compiler
    reports the actual include depth and selected path for every opened file. -/
private def checkSystemRoots (compiler entry : String) (roots user system : List String) :
    IO Unit := do
  let trace ← IO.Process.output {cmd := compiler, args := flags ++
    (roots.flatMap (fun root => ["-I", root])).toArray ++ #["-E", "-H", "-o", "/dev/null", "--", entry]}
  unless trace.exitCode == 0 do throw (IO.userError "Could not check system include tree")
  let mut stack := [false]
  let mut seen := []
  for line in trace.stderr.splitOn "\n" do
    unless line.startsWith "." do continue
    let depth := (line.takeWhile (· == '.')).positions.length
    let file := (line.drop depth).trimAscii.toString
    let standard := system.contains file
    unless depth ≤ stack.length && (standard || user.contains file) do
      throw (IO.userError s!"Unexpected Clang include tree at {file}")
    let parent := stack[depth-1]!
    if standard && !parent then
      let name := (FilePath.mk file).fileName.getD ""
      unless ["type_traits", "utility", "iterator", "cassert"].contains name do
        throw (IO.userError s!"Unmodeled system header {name}")
    if !standard && parent then throw (IO.userError "User include from a system header")
    if standard then seen := file :: seen
    stack := stack.take depth ++ [standard]
  unless system.all seen.contains do throw (IO.userError "Incomplete system include trace")

private def discover (compiler cwd entry header : String) (roots : List String) : IO UnitFiles := do
  let paths ← dependencies compiler entry roots "-MM"
  let all ← dependencies compiler entry roots "-M"
  let mut files := #[]
  for path in paths do
    let name ← label cwd entry header roots (← IO.FS.realPath path).toString
    if files.any (fun f : File => f.source.path == name) then
      throw (IO.userError s!"Multiple dependencies map to {name}")
    files := files.push ⟨path, ⟨name, ← IO.FS.readBinFile path⟩⟩
  let external := all.filter (!paths.contains ·)
  if !external.isEmpty then checkSystemRoots compiler entry roots paths external
  let system ← external.zipIdx.mapM fun (path, i) => do
    let name := (FilePath.mk path).fileName.getD ""
    pure (⟨path, ⟨s!"@system/{i}/{name}", ← IO.FS.readBinFile path⟩⟩ : File)
  return ⟨compiler, roots, files.toList, system⟩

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
  let roots ← if u.system.isEmpty then do
      let ast ← IO.ofExcept (Json.parse output)
      unless kind ast == "TranslationUnitDecl" do throw (IO.userError "Expected a Clang translation unit")
      pure ((children ast).map fun j => ("", j))
    else IO.ofExcept (SystemHeaders.roots output fun path =>
        path.endsWith "/type_traits" || path.endsWith "/bits/move.h" || path.endsWith "/assert.h" ||
          !u.system.any (·.absolute == path))
  let mut last := ""
  let mut decls := #[]
  for (origin, j) in roots do
    let p := position j
    let file := if origin.isEmpty then str p "file" else origin
    if !file.isEmpty then last := file
    if flag j "isImplicit" then continue
    if let some std := u.system.find? (·.absolute == last) then
      if last.endsWith "/assert.h" then
        if let some decl := SystemHeaders.assertionDecl? last j then
          decls := decls.push (std.source, decl)
        continue
      if last.endsWith "/bits/move.h" then
        if let some group := SystemHeaders.moveGroup? j then
          decls := decls.push (std.source, group)
        continue
      for d in ← IO.ofExcept (SystemHeaders.boolTags std.source j) do
        decls := decls.push (std.source, d)
      for d in SystemHeaders.assignmentGroups j do
        decls := decls.push (std.source, d)
      continue
    let some item := u.files.find? (·.absolute == last)
      | throw (IO.userError s!"Unknown declaration origin '{last}'")
    unless (field p "includedFrom").isNull == (item.absolute == main.absolute) do
      throw (IO.userError s!"Inconsistent declaration origin '{last}'")
    if !u.system.isEmpty && SystemHeaders.shadowsStd 1024 j then
      IO.ofExcept (item.source.reject (α := Unit) j "user declaration of std in a system-header unit")
    for d in ← IO.ofExcept (expand item.source item.absolute 128 "" j) do
      if !u.system.isEmpty then IO.ofExcept (SystemHeaders.checkVariables item.source d)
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
    | "CheckedMoves" | "CheckedAssertion" | "CheckedAssignmentTraits" => continue
    | "TypeAliasDecl" | "TypedefDecl" =>
      let _ ← readTy s idx j 32 (qual j)
    | "FunctionDecl" =>
      -- Projected static methods have no receiver. Resolve only their own
      -- scalar aliases, locally to this declaration and its body.
      let supported := fun (target : String) =>
        ["bool","unsigned char","int","unsigned int","long","unsigned long",
          "long long","unsigned long long","float","double"].contains target
      let scope := Aliases.forRecord j
      for (name, target) in scope do
        -- Some short names such as uint8_t have built-in interpretations
        -- under pointers. Check even unsupported targets before filtering.
        if let .ok prior := readTy s idx j 32 name then
          unless supported target && (readTy s idx j 32 target).toOption == some prior do
            s.reject j s!"class alias shadows a known type '{name}'"
      let aliases := scope.filter fun (_, target) => supported target
      let localIdx := {idx with aliases := aliases ++ idx.aliases}
      if let some fn ← readFunction s localIdx j then funcs := fn :: funcs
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

private def headerIndex (s : Source) (decls : List (Source × Json)) (files : List File) : Check Index := do
  let idx ← makeIndex s (decls.map Prod.snd)
  let tags := decls.filterMap fun (_, j) =>
    if flag j "checkedEmptyTag" then some (str j "name") else none
  let moves := decls.flatMap fun (_, j) =>
    if kind j == "CheckedMoves" then (children j).map (fun d => (str d "id", qual d)) else []
  let assertions := decls.filterMap fun (_, j) =>
    if kind j == "CheckedAssertion" then some (str j "id", str j "assertionOrigin") else none
  let assignmentTraits := if decls.any (fun (_, j) => flag j "checkedTrueValue") then
      decls.flatMap fun (_, j) => if kind j == "CheckedAssignmentTraits" then
        (children j).map (fun d => str d "name") else []
    else []
  let pathSources := files.map fun f => (f.absolute, f.source)
  return {idx with
    linkedHeader := true, emptyTags := tags, stdMoves := moves, assertions, assignmentTraits
    pathSources, hasOverlap := Selection.hasOverlap decls}

/-- One already elaborated translation unit, projected onto a declaration
    closure by the project driver. No linking, injected functions, or system
    models. The driver owns source freshness and checks the root identity.
    Static members have a direct function ABI and no receiver parameter.
    Preserve the selected ID, symbol, concrete types, and entire body. -/
def project (rows : List (File × Json)) (target : String) : Check Program := do
  let (first, _) :: _ := rows | throw "Empty declaration projection"
  let decls ← rows.mapM fun (file, d) => do
    let direct := kind d == "CXXMethodDecl" && str d "storageClass" == "static"
    let d := if direct then d.setObjVal! "kind" (.str "FunctionDecl") else d
    unless ["FunctionDecl", "CXXRecordDecl"].contains (kind d) do
      file.source.reject d "unsupported projected declaration"
    SystemHeaders.checkVariables file.source d
    pure (file.source, d)
  let ds ← Selection.renamed "" decls
  let idx ← headerIndex first.source ds (rows.map Prod.fst)
  let p ← readPart idx ds
  unless distinct (p.funcs.map Func.name) && distinct (p.records.map Record.name) &&
      p.funcs.any (·.name == target) && !p.funcs.any (·.name == assertionTarget) &&
      !p.funcs.any (·.name == memcpyTarget) do
    throw "Missing selected definition or conflicting declarations"
  return p

/-- Only explicitly named declarations in the client may denote operations
implemented by a surrounding semantics. No body is supplied to the interpreter.
The ordinary parameter and attribute checks still run in readPart. -/
private def externalIndex (idx : Index) (caller : List (Source × Json))
    (symbols : List String) : Check Index := do
  unless distinct symbols do throw "Duplicate external symbol"
  for name in symbols do
    let [(s, j)] := caller.filter (fun (_, d) =>
      kind d == "FunctionDecl" && str d "mangledName" == name)
      | throw s!"Expected one client declaration for external symbol {name}"
    unless name.startsWith "_Z" && str j "storageClass" == "extern" &&
        flag j "isUsed" && !idx.definitions.contains name && !flag j "variadic" &&
        !flag j "inline" && !flag j "constexpr" &&
        (functionParts j).1.trimAscii == "void".toSlice &&
        (children j).all (fun p => kind p == "ParmVarDecl" &&
          (qual p).endsWith "&" && !(qual p).endsWith "&&" && (children p).isEmpty) do
      s.reject j "expected a used external void declaration with only lvalue reference arguments"
  return {idx with definitions := symbols ++ idx.definitions}

private def translate (root : Source) (files : List File) (defs : List (Source × Json))
    (client : Option Source) (unit : List (Source × Json)) (selected : Bool)
    (symbols : List String) :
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
  let idx ← headerIndex root defs files
  let standalone ← readPart idx defs
  if standalone.funcs.any (·.name == "main") then throw "A library cannot define main"
  if standalone.funcs.isEmpty && standalone.records.isEmpty then throw "No library definitions"
  let idx ← headerIndex (client.getD root) unit files
  let library ← readPart idx included
  let extra ← readPart (← externalIndex idx caller symbols) caller
  let expected ← if selected then Selection.restrict standalone library else pure standalone
  let linked := if selected then standalone else library
  let program : Program := {
    funcs := linked.funcs ++ extra.funcs
    records := linked.records ++ extra.records
    constantFns := linked.constantFns ++ extra.constantFns }
  if program.funcs.any (fun f => f.name == assertionTarget || f.name == memcpyTarget) then
    throw "Reserved system call target"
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
  unless (u.system.map (·.source.path)) == (lib.system.map (·.source.path)) do
    throw (IO.userError "Client and library have different system dependencies")
  for (a, b) in (u.files.drop 1 ++ u.system).zip (lib.files ++ lib.system) do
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
    (instantiate : Option String) (symbols : List String := []) : IO Translation := do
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
    | none => do
      let raw ← declarations lib
      if Selection.hasOverlap raw then pure (← IO.ofExcept (Selection.renamed "a" raw), [])
      else pure (raw, [])
    | some file => do
      let selector := (← IO.FS.realPath file).toString
      let chosen ← discover compiler cwd selector header roots
      checkIncludes lib chosen
      let selected :: _ := chosen.files | throw (IO.userError "Missing selector source")
      if u.files.any (·.source.path == selected.source.path) then
        throw (IO.userError "Expected separate instantiation source")
      let original ← preprocessing lib
      unless (← preprocessing chosen).startsWith original &&
          (← preprocessing u).startsWith original do
        throw (IO.userError "Incompatible preprocessed header or selector configuration")
      let raw := (← declarations chosen).filter (fun (s, _) => s.path != selected.source.path)
      pure (← IO.ofExcept (Selection.renamed "a" raw), [selected])
  let unit ← if link.isSome then do
      let input ← declarations u
      if instantiate.isSome || Selection.hasOverlap input then
        IO.ofExcept (Selection.renamed "b" input)
      else pure input
    else pure defs
  let (standalone, expected, library, program) ← IO.ofExcept
    (translate main.source u.files defs (link.map fun _ => source.source) unit instantiate.isSome symbols)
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
  let options := options ++ String.join (symbols.map (" --external " ++ ·))
  return {standalone, expected, library, program, files := u.files ++ selectionFiles ++ u.system, options, signatures}

end Theseus.Frontend.Header
