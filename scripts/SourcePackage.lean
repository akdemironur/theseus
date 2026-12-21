import Lean

/-! Offline source bundles for trusted Lean projects. All build actions are fixed
here. Installation checks data and copies sources only. Verification uses the
local Lake environment and recompiles in dependency and role order. -/
open Lean System

namespace SourcePackage

structure Translation where
  mod : String
  decl : String
  includes : List String
  headers : List String
  client : String
  deriving ToJson, FromJson

structure Part where
  role : String
  root : String
  modules : List String
  deriving ToJson, FromJson

structure Requirement where
  name : String
  version : Nat
  deriving ToJson, FromJson

structure Plan where
  schema : Nat
  name : String
  version : Nat
  needs : List Requirement
  exports : List String
  sources : List String
  translations : List Translation
  parts : List Part
  roots : List String
  controls : List String
  deriving ToJson, FromJson

structure Bundle where
  plan : Plan
  pins : List (String × String)
  files : List (String × String)
  deriving ToJson, FromJson

def requireThat (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def hash (bytes : ByteArray) : IO String := do
  let result ← IO.Process.binOutput { cmd := "sha256sum" } (some bytes)
  let some output := String.fromUTF8? result.stdout | throw (IO.userError "bad sha256sum")
  let h := (output.take 64).toString
  requireThat (result.exitCode == 0 && h.length == 64 && h.toList.all Char.isHexDigit)
    "sha256sum failed"
  return h

def simple (s : String) : Bool :=
  s.toList.head?.any Char.isAlpha && s.toList.all (fun c => c.isAlphanum || c == '_')

def dotted (s : String) : Bool := (s.splitOn ".").all simple

def relative (s : String) : Bool :=
  (s.splitOn "/").all fun v => v.toList.head?.any Char.isAlphanum &&
    v.toList.all fun c => c.isAlphanum || ['_', '-', '.'].contains c

def roles := ["public", "selector", "provider", "link", "witness", "result", "audit"]

def moduleFile (m ext : String) := m.replace "." "/" ++ "." ++ ext

def source (p : Part) (m : String) :=
  (if p.root == "." then "" else p.root ++ "/") ++ moduleFile m "lean"

def Plan.files (p : Plan) : List String :=
  p.sources ++ p.parts.flatMap fun g => g.modules.map (source g)

def Plan.modules (p : Plan) : List String :=
  p.translations.map (·.mod) ++ p.parts.flatMap (·.modules)

def Translation.files (t : Translation) :=
  (if t.client.isEmpty then [] else [t.client]) ++ t.headers

def distinct (what : String) (xs : List String) : IO Unit := do
  let mut seen : Std.HashSet String := {}
  for x in xs do
    requireThat (!seen.contains x) s!"conflicting {what} {x}"
    seen := seen.insert x

def validate (p : Plan) : IO Unit := do
  requireThat (p.schema == 1 && simple p.name && p.version > 0) "incompatible package format"
  requireThat (p.needs.all fun d => simple d.name && d.name != p.name && d.version > 0)
    "invalid prerequisite"
  distinct "dependency" (p.needs.map (·.name))
  requireThat (!p.translations.isEmpty && !p.exports.isEmpty && !p.roots.isEmpty &&
    !p.controls.isEmpty && (p.exports ++ p.roots ++ p.controls).all dotted) "missing or invalid claims"
  requireThat (p.sources.all fun s => relative s && (s.endsWith ".hpp" || s.endsWith ".cpp"))
    "invalid source path"
  for t in p.translations do
    requireThat (simple t.mod && dotted t.decl && !t.headers.isEmpty &&
      t.headers.all (·.endsWith ".hpp") && (t.client.isEmpty || t.client.endsWith ".cpp") &&
      (t.files ++ t.includes).all relative) s!"invalid translation {t.mod}"
    distinct "translation input" t.files
    distinct "include" t.includes
  for g in p.parts do
    requireThat (roles.contains g.role && !g.modules.isEmpty &&
      (g.root == "." || relative g.root)) "invalid module group"
    for m in g.modules do
      requireThat (dotted m && (simple m || m.startsWith "tests.framework.invoke."))
        s!"invalid application module {m}"
  for role in ["public", "provider", "link", "witness", "result", "audit"] do
    requireThat (p.parts.any (·.role == role)) s!"missing role {role}"
  for m in p.modules do
    requireThat (!["Theseus","Lean","Batteries","Std","Init","Iris","Lake","Qq","Main",
      "PackageAudit","tests"].contains m) s!"reserved module {m}"
  distinct "source" p.files
  distinct "declaration" p.exports
  distinct "translation" (p.translations.map (·.decl))
  distinct "module" p.modules
  distinct "claim" (p.roots ++ p.controls)

def fileBytes (root : FilePath) (s : String) : IO ByteArray := do
  let mut path := root
  for segment in s.splitOn "/" do
    path := path / segment
    let expected := if path == root / s then IO.FS.FileType.file else .dir
    requireThat ((← path.symlinkMetadata).type == expected) s!"unexpected file type {path}"
  IO.FS.readBinFile path

def newFile (path : FilePath) (bytes : ByteArray) : IO Unit := do
  if let some parent := path.parent then IO.FS.createDirAll parent
  IO.FS.withFile path .writeNew fun h => h.write bytes

def readData {α : Type} [ToJson α] [FromJson α] (file : FilePath) : IO α := do
  requireThat ((← file.symlinkMetadata).type == .file) s!"expected regular file {file}"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let a : α ← IO.ofExcept (fromJson? j)
  requireThat (toJson a == j) s!"unexpected fields in {file}"
  return a

def tools := ["tests.framework.KernelDeps","tests.framework.AuditModules",
  "tests.framework.AuditParts","tests.framework.PackageScope"]

def pins : IO (List (String × String)) := do
  let paths := ["lean-toolchain","lakefile.toml","lake-manifest.json","scripts/SourcePackage.lean",
    "Theseus/Frontend/Import.lean","Theseus/Frontend/Header.lean","Theseus/Declarations.lean"] ++
    tools.map (moduleFile · "lean")
  paths.mapM fun s => do return (s, ← hash (← fileBytes "." s))

def inventory (root : FilePath) (files : List String) : IO Unit := do
  requireThat ((← root.symlinkMetadata).type == .dir) "expected a source directory"
  let mut dirs := [""]
  while let d :: rest := dirs do
    dirs := rest
    for f in ← (root / d).readDir do
      let rel := d ++ f.fileName
      match (← f.path.symlinkMetadata).type with
      | .dir =>
        requireThat (files.any (·.startsWith (rel ++ "/"))) s!"unexpected directory {rel}"
        dirs := (rel ++ "/") :: dirs
      | .file => requireThat (files.contains rel) s!"unexpected member {rel}"
      | _ => throw (IO.userError s!"special file {rel}")

def readBundle (root : FilePath) : IO Bundle := do
  let b : Bundle ← readData (root / "bundle.json")
  validate b.plan
  requireThat (b.pins == (← pins)) "incompatible verifier or Lake dependencies"
  requireThat (b.files.map Prod.fst == b.plan.files) "invalid file inventory"
  inventory root ("bundle.json" :: b.plan.files.map ("src/" ++ ·))
  for (s, h) in b.files do
    requireThat ((← hash (← fileBytes (root / "src") s)) == h) s!"stale input {s}"
  return b

def publish (src out : FilePath) (p : Plan) : IO Unit := do
  IO.FS.createDir out
  let files ← p.files.mapM fun s => do
    let bytes ← fileBytes src s
    newFile (out / "src" / s) bytes
    return (s, ← hash bytes)
  let b : Bundle := ⟨p, ← pins, files⟩
  newFile (out / "bundle.json") ((toJson b).pretty ++ "\n").toUTF8

def closure (all : List Bundle) (name : String) : IO (List Bundle) := do
  requireThat (all.any (·.plan.name == name)) s!"missing package {name}"
  let mut needed := [name]
  for _ in [:all.length] do
    for b in all do
      if needed.contains b.plan.name then
        for req in b.plan.needs do
          unless needed.contains req.name do needed := req.name :: needed
  let mut order := []
  let mut ready := []
  for _ in [:all.length] do
    for b in all do
      if needed.contains b.plan.name && !ready.contains b.plan.name &&
          b.plan.needs.all (fun req => ready.contains req.name) then
        order := b :: order
        ready := b.plan.name :: ready
  requireThat (ready.length == needed.length) "missing or cyclic package dependency"
  return order.reverse

def checkSet (all : List Bundle) : IO Unit := do
  let plans := all.map (·.plan)
  distinct "package" (plans.map (·.name))
  distinct "declaration" (plans.flatMap (·.exports))
  distinct "translation" (plans.flatMap fun p => p.translations.map (·.decl))
  distinct "module" (plans.flatMap (·.modules))
  distinct "source" (plans.flatMap (·.files))
  distinct "claim" (plans.flatMap fun p => p.roots ++ p.controls)
  for p in plans do
    for req in p.needs do
      let some dep := plans.find? (·.name == req.name)
        | throw (IO.userError s!"missing dependency {req.name}")
      requireThat (req.version == dep.version) s!"incompatible version {req.name}"
    let available := (← closure all p.name).flatMap (·.plan.sources)
    let used := p.translations.flatMap Translation.files
    for path in used do
      requireThat (available.contains path) s!"missing source dependency {path}"
    for path in p.sources do
      requireThat (used.contains path) s!"unused source {path}"

def installed (project : FilePath) : IO (List Bundle) := do
  let root := project / "packages"
  requireThat ((← root.symlinkMetadata).type == .dir) "invalid package directory"
  let bundles ← (← root.readDir).toList.mapM fun e => do
    let b ← readBundle e.path
    requireThat (b.plan.name == e.fileName) "misnamed package"
    return b
  let ordered := bundles.mergeSort fun a b => a.plan.name < b.plan.name
  checkSet ordered
  return ordered

def install (input project : FilePath) : IO Unit := do
  let b ← readBundle input
  let root := project / "packages"
  IO.FS.createDirAll root
  let current ← installed project
  let dst := root / b.plan.name
  if let some prev := current.find? (·.plan.name == b.plan.name) then
    requireThat (toJson prev == toJson b) s!"conflicting package {b.plan.name}"
  else
    checkSet (b :: current)
    publish (input / "src") dst b.plan
    requireThat (toJson (← readBundle dst) == toJson b) "changed during install"
  IO.println s!"installed {b.plan.name} v{b.plan.version} ({b.files.length} sources)"

structure Build where
  root : FilePath
  cli : FilePath
  deps : String
  plans : List Plan

def Build.run (b : Build) (id cmd : String) (args : List String)
    (dirs : List String := []) (artifact : Option FilePath := none) : IO String := do
  let search := String.intercalate ":" ((dirs.map fun (d : String) => (b.root / d).toString) ++ [b.deps])
  let logDir := b.root / "logs" / id
  IO.FS.createDirAll logDir
  let invocation := Json.mkObj [("cmd", toJson cmd),("args", toJson args),
    ("cwd", toJson b.root.toString),("LEAN_PATH", toJson search)]
  newFile (logDir / "command.json") invocation.pretty.toUTF8
  let start ← IO.monoMsNow
  let result ← IO.Process.output {
    cmd, args := args.toArray, cwd := some b.root
    env := #[("LEAN_PATH",some search),("LEAN_NUM_THREADS",some "1"),("LEAN_SRC_PATH",none)] }
  let stop ← IO.monoMsNow
  let digest ← if result.exitCode == 0 then
      artifact.mapM fun path => do hash (← IO.FS.readBinFile path)
    else pure none
  newFile (logDir / "stdout") result.stdout.toUTF8
  newFile (logDir / "stderr") result.stderr.toUTF8
  newFile (logDir / "status.json") (Json.mkObj [("exit", toJson result.exitCode.toNat),
    ("startMs", toJson start), ("endMs", toJson stop), ("sha256", toJson digest),
    ("elapsedMs", toJson (stop-start))]).pretty.toUTF8
  IO.println s!"{id} {result.exitCode} ({stop-start} ms)"
  requireThat (result.exitCode == 0 && result.stderr.isEmpty)
    s!"{id} failed, see {logDir}"
  return result.stdout

def Build.compile (b : Build) (m dir root : String) (deps : List String) : IO Unit := do
  let obj := b.root / dir / moduleFile m "olean"
  IO.FS.createDirAll obj.parent.get!
  let src := (FilePath.mk root) / moduleFile m "lean"
  let log ← b.run m "lean" ["-j1", "-R", root, "-o", obj.toString, src.toString] deps (some obj)
  requireThat (!(log.contains "warning:") && !(log.contains "error:"))
    s!"unexpected diagnostic from {m}"

def Build.translate (b : Build) (t : Translation) : IO Unit := do
  let target := "native/" ++ moduleFile t.mod "lean"
  let kind := if t.client.isEmpty then ["--library"] else ["--link",t.headers.head!]
  let args := ["import", t.files.head!, target, "--name", t.decl] ++ kind ++
    ["--declarations"] ++ t.includes.flatMap (fun i => ["--include", i])
  let dest := some (b.root / target)
  discard <| b.run ("write-" ++ t.mod) b.cli.toString (args ++ ["--write"]) [] dest
  discard <| b.run ("check-" ++ t.mod) b.cli.toString args [] dest
  let hashes ← t.files.mapM fun f => do return s!"-- {f} SHA256 {← hash (← fileBytes b.root f)}"
  let lines := (← IO.FS.readFile (b.root / target)).splitOn "\n"
  let actual := lines.filter fun line => line.startsWith "-- " && line.contains " SHA256 " &&
    !line.startsWith "-- Declarations "
  requireThat (actual == hashes && lines.contains s!"def {t.decl} : Theseus.Program :=" &&
    lines.any (·.startsWith s!"def {t.decl}_declarations :")) s!"translation mismatch {t.mod}"
  b.compile t.mod "native" "native" []

def Build.phase (b : Build) (role : String) : IO Unit := do
  let (dest, dirs) := match role with
    | "public" => ("proofs", ["proofs"])
    | "witness" => ("witness", ["native", "witness"])
    | "result" | "audit" => ("proofs", ["proofs","native","witness"])
    | _ => ("proofs", ["proofs","native"])
  for p in b.plans do
    for g in p.parts do
      if role == g.role then
        for m in g.modules do b.compile m dest g.root dirs

def quoted (ns : List String) :=
  "[" ++ String.intercalate "," (ns.map ("`" ++ ·)) ++ "]"

def Build.audit (b : Build) : IO Unit := do
  let modules := b.plans.flatMap (·.modules)
  let mut lines := (modules ++ tools).map ("import " ++ ·)
  lines := lines ++ ["open Lean Theseus.Tests", "set_option maxHeartbeats 12000000",
    "run_cmd Lean.Elab.Command.liftCoreM do",
    "  checkScope (← getEnv) " ++ quoted modules]
  for p in b.plans do
    let claims := p.roots ++ p.controls
    let app := p.translations.map (·.mod) ++
      (p.parts.filter (·.role != "audit")).flatMap (·.modules)
    lines := lines ++ ["run_cmd Lean.Elab.Command.liftCoreM do", "  let env ← getEnv",
      "  let modules := " ++ quoted app, "  let roots := " ++ quoted claims,
      "  for r in roots do",
      "    let some idx := env.getModuleIdxFor? r | throwError \"unresolved {r}\"",
      "    unless modules.contains env.header.moduleNames[idx.toNat]! do",
      "      throwError \"foreign root {r}\"",
      "    let some (.thmInfo _) := env.checked.get.find? r | throwError \"expected theorem {r}\"",
      "  checkParts env modules [] roots"] ++ claims.map ("#print axioms " ++ ·)
  newFile (b.root / "PackageAudit.lean") (String.intercalate "\n" lines ++ "\n").toUTF8
  let dirs := ["proofs","native","witness"]
  b.compile "PackageAudit" "proofs" "." dirs
  let all := "PackageAudit" :: modules ++ tools
  let output ← b.run "replay" "leanchecker" ("-v" :: all) dirs
  let expected := all.map ("replaying " ++ ·)
  requireThat ((output.trimAscii.toString.splitOn "\n").mergeSort == expected.mergeSort)
    "incomplete or unexpected kernel replay"

def build (project : FilePath) (name : String) (out : FilePath) (early : Bool) : IO Unit := do
  let bs ← closure (← installed project) name
  let lake ← IO.currentDir
  let deps ← IO.getEnv "LEAN_PATH"
  let paths := [lake / ".lake/packages/Qq/.lake/build/lib/lean",
    lake / ".lake/packages/batteries/.lake/build/lib/lean",
    lake / ".lake/packages/iris/Iris/.lake/build/lib/lean",
    lake / ".lake/build/lib/lean",(← getBuildDir) / "lib/lean"]
  let search := String.intercalate ":" (paths.map (·.toString))
  requireThat (deps == some search) "use lake env with LEAN_PATH unset"
  let plans := bs.map (·.plan)
  for m in plans.flatMap (·.modules) ++ tools ++ ["PackageAudit"] do
    for path in paths do
      requireThat (!(← (path / moduleFile m "olean").pathExists)) s!"shadowed module {m}"
  IO.FS.createDir out
  let root ← IO.FS.realPath out
  requireThat (!root.toString.contains ':') "colon in output path"
  let b : Build := ⟨root, lake / ".lake/build/bin/theseus", search, plans⟩
  newFile (root / "inputs.json") (toJson bs).pretty.toUTF8
  newFile (root / "lean-toolchain") (← fileBytes lake "lean-toolchain")
  newFile (root / "lakefile.toml") "name = \"consumer\"\n".toUTF8
  for pkg in bs do
    for (s, h) in pkg.files do
      let bytes ← fileBytes (project / "packages" / pkg.plan.name / "src") s
      requireThat ((← hash bytes) == h) s!"changed source {s}"
      newFile (root / s) bytes
  IO.FS.createDir (root / "native")
  b.phase "public"
  for p in plans do
    for t in p.translations do b.translate t
  b.phase "selector"
  if early then
    IO.println "selected public client inputs only"
    return
  for role in ["provider","link","witness","result"] do b.phase role
  for m in tools do
    let path := moduleFile m "lean"
    newFile (root / path) (← fileBytes lake path)
    b.compile m "proofs" "." ["proofs"]
  b.phase "audit"
  b.audit
  let roots := plans.flatMap fun p => p.roots ++ p.controls
  newFile (root / "verified.json") (toJson roots).pretty.toUTF8
  IO.println s!"verified {name}, {roots.length} claims"

def create (recipe out src : FilePath) : IO Unit := do
  let p : Plan ← readData recipe
  validate p
  publish src out p
  IO.println s!"created {p.name} v{p.version} ({p.files.length} sources)"

end SourcePackage

open SourcePackage

def main (args : List String) : IO Unit := do
  match args with
  | ["create", recipe, out] => create recipe out "."
  | ["create", recipe, out, src] => create recipe out src
  | ["verify", project, name, out] => build project name out false
  | ["select", project, name, out] => build project name out true
  | ["install", input, project] => install input project
  | ["inspect", project, name] =>
    let bs ← closure (← installed project) name
    IO.println (toJson (bs.map (·.plan))).pretty
  | _ => throw (IO.userError "expected create PLAN DEST [SOURCE], install BUNDLE PROJECT, inspect PROJECT NAME, or select/verify PROJECT NAME OUT")
