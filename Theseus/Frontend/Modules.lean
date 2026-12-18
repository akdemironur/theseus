import Theseus.Frontend

/-! The untrusted Clang bridge for a primary interface and one importer.
    No object code is generated. Identity resolution is done on typed ASTs. -/
namespace Theseus.Frontend.Modules
open Lean (Json)

private def top (ast : Json) := (children ast).filter (!flag · "isImplicit")

private def published (ast : Json) : List Json :=
  ((top ast).filter (fun j => kind j == "ExportDecl")).flatMap children

private def flatten (ast : Json) : List Json :=
  (top ast).flatMap fun j => if kind j == "ExportDecl" then children j else [j]

private def localIds : Nat → Json → List String
  | 0, _ => []
  | n+1, j => str j "id" :: (children j ++ filler j).flatMap (localIds n)

/-- Imported references are stubs with ids from the importing Clang process.
    Resolve functions by name and full type, fields by owner and declaration
    name. An unrelated local with the same spelling keeps its own id. -/
private def linkRefs (s : Source) (exports : List Json) (locals : List String) :
    Nat → Json → Check (List (String × String))
  | 0, j => s.reject j "module declaration nesting limit"
  | n+1, j => do
    let nested := (← (children j ++ filler j).mapM (linkRefs s exports locals n)).flatten
    match kind j with
    | "DeclRefExpr" =>
      let ref := field j "referencedDecl"
      let id := str ref "id"
      if locals.contains id then return nested
      let [target] := exports.filter (fun d => kind d == kind ref &&
          str d "name" == str ref "name" && qual d == qual ref)
        | s.reject j "unresolved or ambiguous imported declaration"
      return (id, "module." ++ str target "id") :: nested
    | "MemberExpr" =>
      let [base] := children j | s.reject j "expected an imported object"
      let owner := ((qual base).dropSuffix "*").toString.trimAscii.toString
      let owner := (owner.dropPrefix "const ").toString
      let some r := exports.find? (fun d =>
        kind d == "CXXRecordDecl" && str d "name" == owner)
        | s.reject j "unknown imported class"
      let some f := (children r).find? (fun d =>
        kind d == "FieldDecl" && str d "name" == str j "name")
        | s.reject j "expected an imported data member"
      return (str j "referencedMemberDecl", "module." ++ str f "id") :: nested
    | _ => return nested

private def renameIds (unit : String) (links : List (String × String)) : Nat → Json → Json
  | 0, j => j
  | n+1, .arr xs => .arr (xs.map (renameIds unit links n))
  | n+1, .obj obj => Json.mkObj (obj.toList.map fun (key, v) =>
    match v with
    | .str id =>
      -- Clang can give internal-linkage functions the same mangled name in
      -- different translation units. Give module definitions their own keys.
      -- A linked reference resolves the target's id before consulting this key.
      if key == "mangledName" && unit == "module" && !id.isEmpty then
        (key, .str ("module." ++ id))
      else if ["id", "referencedMemberDecl", "previousDecl", "typeAliasDeclId"].contains key then
        (key, .str ((links.lookup id).getD (unit ++ "." ++ id)))
      else (key, v)
    | _ => (key, renameIds unit links n v))
  | _, j => j

private def global (s : Source) (idx : Index) (j : Json) : Check Global := do
  let param ← binding s idx j
  unless qual j == "int" && !param.isRef && (str j "storageClass").isEmpty &&
      (str j "tls").isEmpty && !flag j "inline" do
    s.reject j "expected an ordered module int definition"
  let [a] := children j | s.reject j "expected one global initializer"
  let init ← expr s idx a
  match init with
  | .lit .. => return ⟨param, init, false⟩
  | .call _ fn _ =>
    if idx.constantFns.contains fn then s.reject j "potentially constant module call"
    return ⟨param, init, true⟩
  | .cast _ "LValueToRValue" (.unary _ op _ _) | .unary _ op _ _ =>
    unless op == "++" || op == "--" do s.reject j "unsupported global initializer"
    return ⟨param, init, true⟩
  | _ => s.reject j "expected literal, non-constexpr call, or increment initializer"

def translate (name : String) (a : Source) (interface : Json) (b : Source) (user : Json) :
    Check Program := do
  let exposed := published interface
  let imports := (top user).filter (fun d => kind d == "ImportDecl")
  unless imports.length == 1 do throw s!"{b.path}:1:1: expected exactly one module import"
  let some firstDecl := (top user).head? | throw s!"{b.path}:1:1: expected a module import"
  unless kind firstDecl == "ImportDecl" do b.reject firstDecl "expected import before declarations"
  let links ← linkRefs b exposed (localIds 512 user) 512 user
  let decls := (flatten interface).map (renameIds "module" [] 1024)
  let clients := ((top user).filter (fun j => kind j != "ImportDecl")).map
    (renameIds "importer" links 1024)
  let idx ← makeIndex a (decls ++ clients)
  let mut funcs := []
  let mut records := []
  let mut first := []
  let mut last := []
  for (isModule, s, items) in [(true, a, decls), (false, b, clients)] do
    for j in items do
      checkAttributes s j
      unless (field (position j) "includedFrom").isNull do s.reject j "module includes"
      match kind j with
      | "FunctionDecl" =>
        if let some fn ← readFunction s idx j then funcs := fn :: funcs
      | "CXXRecordDecl" =>
        unless isModule && flag j "completeDefinition" && (field j "bases").isNull &&
            (children j).all (fun x => flag x "isImplicit" || kind x == "FieldDecl") do
          s.reject j "expected a module aggregate with data members"
        let (r, fs) ← readRecord s idx j
        records := r :: records
        funcs := fs ++ funcs
      | "VarDecl" =>
        let g ← global s idx j
        if isModule then first := g :: first else last := g :: last
      | _ => s.reject j "unsupported module declaration"
  unless funcs.any (fun f : Func => f.name == "main") do throw s!"{b.path}:1:1: missing main"
  let exports := (exposed.map (renameIds "module" [] 1024)).map fun j =>
    if (str j "mangledName").isEmpty then name ++ "::" ++ str j "name"
    else str j "mangledName"
  return {
    funcs, records, constantFns := idx.constantFns
    moduleLink := some ⟨name, exports, first.reverse, last.reverse⟩ }

private def clang (cmd : String) (args : Array String) : IO (Check String) := do
  let out ← IO.Process.output { cmd, args := #["--target=x86_64-pc-linux-gnu", "-std=c++20",
    "-pedantic-errors", "-ffp-contract=off", "-fno-color-diagnostics"] ++ args }
  if out.exitCode != 0 then return .error s!"Clang rejected input: {out.stderr.trimAscii}"
  return .ok out.stdout

def load (modulePath input : String) : IO (Check Program) := do
  try
    let cmd ← findClang
    let path ← IO.FS.realPath modulePath
    let caller ← IO.FS.realPath input
    let some name := path.fileStem | return .error s!"{modulePath}:1:1: invalid module path"
    unless !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '_') do
      return .error s!"{modulePath}:1:1: expected a simple named module filename"
    let a : Source := ⟨modulePath, ← IO.FS.readBinFile path⟩
    let b : Source := ⟨input, ← IO.FS.readBinFile caller⟩
    IO.FS.withTempDir fun dir => do
      let pcm := (dir / (name ++ ".pcm")).toString
      let res ← clang cmd #["-x", "c++-module", "--precompile", "-o", pcm, "--", path.toString]
      if let .error msg := res then return .error msg
      let flags := #["-fsyntax-only", "-Xclang", "-ast-dump=json"]
      let ast ← clang cmd (#["-x", "c++-module"] ++ flags ++ #["--", path.toString])
      let user ← clang cmd (#["-x", "c++", s!"-fmodule-file={name}={pcm}"] ++ flags ++ #["--", caller.toString])
      return do translate name a (← Json.parse (← ast)) b (← Json.parse (← user))
  catch e => return .error s!"{modulePath}: {e}"

end Theseus.Frontend.Modules
