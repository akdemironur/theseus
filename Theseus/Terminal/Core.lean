import Lean.Data.Json
import Std

/-! Small, native protocol and SDK utilities. All child processes use argv arrays. -/
namespace Theseus.Terminal
open Lean System

abbrev obj := Json.mkObj
abbrev js := Json.str
abbrev field := Json.getObjValD
def str (j : Json) (k : String) := ((field j k).getStr?).toOption.getD ""
def rows (j : Json) (k : String) := ((field j k).getArr?).toOption.getD #[]
def num (j : Json) (k : String) := ((field j k).getNat?).toOption.getD 0
def pairs (j : Json) := (j.getObj?.toOption.map (·.toList)).getD []
def without (j : Json) (ks : List String) := obj ((pairs j).filter fun x => !ks.contains x.1)
def status (code : String) (xs : List (String × Json) := []) := obj (("status", js code) :: xs)
def reject {α} (code message : String) (xs : List (String × Json) := []) : IO α :=
  throw (IO.userError (status code (("message",js message) :: xs)).compress)

def diagnostic (e : IO.Error) : Json :=
  match Json.parse e.toString with
  | .ok j => if (str j "status").isEmpty then fallback else j
  | _ => fallback
where fallback := status "invalid_input" [("message",js e.toString)]

def read (p : FilePath) : IO Json := do
  unless ← p.pathExists do reject "missing_input" s!"Missing {p}"
  let .ok j := Json.parse (← IO.FS.readFile p) | reject "invalid_input" s!"Malformed JSON in {p}"
  return j

/-- A supplied file must contain a nonempty batch. An interview with no
    file starts without answers. -/
def readExampleRows (file : Option String) : IO (Array Json) := do
  let some path := file | return #[]
  let .ok data := (← read path).getArr? | reject "invalid_input" "Expected a JSON array of examples"
  unless 0 < data.size && data.size ≤ 32 do reject "invalid_input" "Supply 1 to 32 examples"
  return data

def save (p : FilePath) (s : String) : IO Unit := do
  IO.FS.createDirAll (p.parent.getD ".")
  let tmp := p.addExtension s!"{← IO.Process.getPID}.tmp"
  IO.FS.withFile tmp .writeNew fun h => h.putStr s
  IO.FS.rename tmp p

def write (p : FilePath) (j : Json) := save p (j.pretty ++ "\n")

def sha (s : String) : IO String := do
  let r ← IO.Process.output {cmd := "sha256sum"} (some s)
  let h := (r.stdout.take 64).toString
  unless r.exitCode == 0 && h.length == 64 do reject "missing_input" "sha256sum failed"
  return h

def hashFiles (ps : Array FilePath) : IO String := do
  let mut data := ""
  for i in [:ps.size:256] do
    let xs := (ps.extract i (i+256)).map (·.toString)
    let r ← IO.Process.output {cmd := "sha256sum", args := #["--"] ++ xs}
    unless r.exitCode == 0 do reject "missing_input" r.stderr
    data := data ++ r.stdout
  sha data

def difference (a b : String) : IO String := IO.FS.withTempDir fun dir => do
  save (dir/"old") a
  save (dir/"new") b
  let r ← IO.Process.output {cmd := "diff", args := #["-u","-L","old","-L","new","old","new"], cwd := some dir}
  if r.exitCode > 1 then reject "missing_input" r.stderr
  return r.stdout

def valid (s : String) : Bool :=
  match s.toList with
  | c :: rest => c.isAlpha && rest.all fun x => x.isAlphanum || x == '_'
  | _ => false

abbrev Env := Array (String × Option String)
structure Runtime where
  root : FilePath
  paths : Array FilePath
  lean : FilePath
  version : String
  env : Env
  installed : Bool

def Runtime.localEnv (rt : Runtime) (dir : FilePath) : Env :=
  rt.env.push ("LEAN_PATH", some (String.intercalate ":" ((dir :: rt.paths.toList).map toString)))

def runtime : IO Runtime := do
  let base := ((← IO.appPath).parent.bind (·.parent)).getD "."
  let installed ← (base/"lean-toolchain").pathExists
  let root := if installed then base else (base/"../..")
  let root ← IO.FS.realPath root
  let mut paths := #[root/"lib/lean"]
  unless installed do
    paths := #[root/".lake/build/lib/lean"]
    for pkg in ["iris/Iris","Qq","batteries"] do
      paths := paths.push (root/".lake/packages"/pkg/".lake/build/lib/lean")
  let toolchain := (← IO.FS.readFile (root/"lean-toolchain")).trimAscii.toString
  let mut env : Env := #[("ELAN_TOOLCHAIN",some toolchain), ("LEAN_NUM_THREADS",some "1"),
    ("LEAN_PATH",some (String.intercalate ":" (paths.toList.map toString))),
    ("LEAN_SRC_PATH",none),("LEAN_SYSROOT",none)]
  -- Do not invoke a version-manager shim that might provision a missing pin.
  let installedVersions ← try
    pure (some (← IO.Process.run {cmd := "elan", args := #["toolchain","list"], env, cwd := root}))
  catch _ => pure none
  if let some versions := installedVersions then
    unless (versions.splitOn "\n").any fun line => (line.splitOn " ").head? == some toolchain do
      reject "missing_input" s!"Install {toolchain} locally before using this offline SDK"
  let home ← try IO.Process.output {cmd := "lean", args := #["--print-prefix"], env, cwd := root}
    catch _ => reject "missing_input" s!"Put Lean ({toolchain}) on PATH before using the SDK"
  unless home.exitCode == 0 do reject "missing_input" s!"Install {toolchain}. {home.stderr}"
  let bin := FilePath.mk home.stdout.trimAscii.toString / "bin"
  env := env.push ("PATH", some (bin.toString ++ ":" ++ (← IO.getEnv "PATH").getD ""))
  let lean := bin / "lean"
  let version ← IO.Process.run {cmd := lean.toString, args := #["--version"], env}
  unless version.contains "version 4.37.1," && (← (bin/"leanchecker").pathExists) do
    reject "missing_input" s!"Expected {toolchain} with leanchecker, found {version}"
  return ⟨root,paths,lean,version.trimAscii.toString,env,installed⟩

private def Runtime.probe (rt : Runtime) (installing : Bool) (modelLaws := false) : IO (Json × String) := do
  let version (cmd : String) : IO String := do
    try IO.Process.run {cmd, args := #["--version"]}
    catch _ => reject "missing_input" s!"Cannot run {cmd} --version. Check the installation and PATH."
  for cmd in ["sha256sum","timeout","diff"] do discard (version cmd)
  let clang ← try version "clang++-22" catch _ => version "clang++"
  unless clang.contains "version 22." &&
      (clang.contains "Target: x86_64" || clang.contains "Target: arm64-apple-darwin") do
    reject "unsupported" s!"Expected LP64 Clang 22, found {clang}"
  let imports := "import Theseus.SDK\n" ++ (if modelLaws then "import Theseus.ModelLaws\n" else "")
  let query := if installing then include_str "SDKImports.lean.in" else ""
  let probe ← IO.Process.output {cmd := rt.lean.toString, args := #["--stdin"], env := rt.env}
    (some (imports ++ query))
  unless probe.exitCode == 0 do
    reject "missing_input" s!"Incompatible SDK or package. Reinstall. {probe.stdout}{probe.stderr}"
  let report := status "ready" [("lean",js rt.version),("clang",js clang),("installed",toJson rt.installed),
    ("paths",toJson (rt.paths.map toString)),("root",js rt.root.toString)]
  return (report, probe.stdout)

def Runtime.doctor (rt : Runtime) : IO Json := return (← rt.probe false).1

def artifacts (dir : FilePath) : IO (Array FilePath) := do
  return ((← dir.walkDir).filter (fun p => ["olean","private","server","ir","sig"].contains
    (p.extension.getD ""))).qsort (fun x y => x.toString < y.toString)

def Runtime.checkers (rt : Runtime) : IO (Array FilePath) := do
  return #[← IO.appPath, rt.lean, (rt.lean.parent.getD ".")/"leanchecker", rt.root/"scripts/Trust.lean"]

-- The full installation identifies a build session and its caches. It can
-- change between two proofs of the same semantic contract.
def Runtime.toolId (rt : Runtime) (strong : Bool) : IO String := do
  let mut ps ← rt.checkers
  for dir in rt.paths do ps := ps ++ (← artifacts dir)
  if strong then
    -- Check the actual installed artifacts, including split IR and signatures.
    -- Keep a deterministic input order independent of completion order.
    let stride := (ps.size+3)/4
    let mut tasks := #[]
    for i in [:4] do
      tasks := tasks.push (← IO.asTask (hashFiles (ps.extract (i*stride) ((i+1)*stride))) .dedicated)
    let mut parts := #[]
    for t in tasks do
      match t.get with
      | .ok part => parts := parts.push part
      | .error e => throw e
    return ← sha (toJson parts).compress
  let mut state := rt.version
  for p in ps do
    let m ← p.metadata
    state := state ++ s!"{p}:{m.byteSize}:{m.modified.sec}:{m.modified.nsec}\n"
  sha state

-- Do not ship arbitrary checkout files or build products left in an example.
private def sdkFiles : List String :=
  let sample (dir : String) (files : List String) :=
    ("CMakeLists.txt" :: files).map fun f => s!"examples/terminal/{dir}/{f}"
  let proof := ["Proof.lean", "Spec.lean"]
  ["lean-toolchain", "lake-manifest.json", "LICENSE", "THIRD_PARTY_NOTICES.md", "scripts/Trust.lean",
    "skills/theseus-verify/SKILL.md", "skills/theseus-verify/agents/openai.yaml",
    "lib/cmake/Theseus/TheseusConfig.cmake", "lib/cmake/Theseus/TheseusTests.cmake",
    "examples/interface/decoder.cpp", "tests/repairability/bound.py",
    "tests/repairability/memory/buffers.cpp"] ++
  (["Lean", "Lean-dependencies", "iris", "batteries", "Qq", "Boost-1.0"].map
    fun name => s!"licenses/{name}.txt") ++
  (["Terminal", "TerminalAPI", "TerminalProof", "TerminalTroubleshooting", "CompilationDatabase",
    "Selection", "Calendar", "Tasks", "ContractAudit", "Playback", "Repairability", "Trust", "QueryContracts"].map
    fun name => s!"docs/{name}.md") ++
  sample "audit" ("flag.cpp" :: proof) ++
  sample "calendar" (proof ++ ["selector.cpp", "Provider.lean", "check.sh", "caller/Client.lean",
    "caller/Proof.lean", "caller/Spec.lean", "mutant/Proof.lean"]) ++
  sample "configuration" (proof ++ ["config.in", "policy.hpp", "selected value.cpp"]) ++
  sample "lifetime" ("release.cpp" :: proof) ++
  sample "playback" ["Constant.lean", "Constant.lean.in", "Correct.lean.in", "Evidence.lean",
    "Intent.lean.in", "LessEqual.lean", "LessEqual.lean.in", "Search.lean", "Strong.lean",
    "check.sh", "search.cpp"] ++
  sample "readings" ["readings.cpp", "cases.json", "Reviewed.lean", "demo.py"] ++
  sample "adjustments" ["adjustments.cpp", "cases.json"] ++
  sample "lookup" ["lookup.cpp", "cases.json", "intent.json"] ++
  sample "adjacent" ["adjacent.cpp", "cases.json"] ++
  sample "balances" ["balances.cpp", "cases.json"] ++
  sample "subarrays" ["subarrays.cpp", "cases.json"] ++
  sample "transform" ["transform.cpp", "cases.json"] ++
  sample "crossing" ["crossing.cpp", "cases.json"] ++
  sample "distance" ["distance.cpp", "cases.json"] ++
  sample "windows" ["windows.cpp", "cases.json", "indices.cpp", "indices.json", "first.cpp"] ++
  sample "excursions" ["excursions.cpp", "cases.json"] ++
  sample "records" ["records.cpp", "cases.json"] ++
  sample "extrema" ["extrema.cpp", "cases.json"] ++
  sample "transitions" ["transitions.cpp", "cases.json"] ++
  sample "streaks" ["streaks.cpp", "cases.json", "singletons.json"] ++
  sample "restock" ("restock.cpp" :: proof) ++
  sample "ring" ("selector.cpp" :: proof) ++
  sample "search" (["search.cpp", "invariant/Model.lean", "invariant/Proof.lean", "invariant/run.py",
    "discovery/Proof.lean", "discovery/Summary.lean", "discovery/run.py",
    "discovery/ends/search.cpp", "discovery/ends/Spec.lean", "discovery/ends/Model.lean",
    "discovery/ends/Proof.lean",
    "discovery/binary/Proof.lean", "discovery/binary/Model.lean"] ++
    ["automatic", "manual", "count"].flatMap
    fun dir => proof.map fun f => s!"{dir}/{f}") ++
  sample "selection" ["client.cpp", "library files/values.hpp"] ++
  sample "tasks/flag" (proof ++ ["flag.cpp", "tasks.json", "TaskBlue.lean", "TaskExchange.lean",
    "TaskRed.lean", "TaskWhite.lean"]) ++
  sample "tasks/stamp" (proof ++ ["main.cpp", "stamp.hpp", "tasks.json", "TaskClient.lean",
    "TaskProvider.lean", "TaskRepresentation.lean", "TaskStore.lean"])

private def Runtime.packageFiles (rt : Runtime) (modelLaws : Bool) : IO (Array (FilePath × FilePath)) := do
  let (_, output) ← rt.probe true modelLaws
  let .ok modules := Json.parse output >>= fromJson? (α := Array (String × Bool))
    | reject "missing_input" s!"Cannot read the compiled SDK imports. {output}"
  let mut files := sdkFiles.toArray.map fun (path : String) => (rt.root / path, FilePath.mk path)
  for (path, split) in modules do
    let some dir := rt.paths.find? fun root => path.startsWith (root.toString ++ "/")
      | reject "missing_input" s!"SDK import outside the build directories: {path}"
    let rel := FilePath.mk (path.drop (dir.toString.length + 1)).toString
    let parts := if split then ["olean", "olean.server", "olean.private", "ir.sig", "ir"] else ["olean"]
    for ext in parts do
      let part := rel.withExtension ext
      files := files.push (dir / part, "lib/lean" / part)
  -- Resolve and validate everything before creating the installation directory.
  for (src, _) in files do
    unless (← src.pathExists) && (← IO.FS.realPath src) == src && (← src.metadata).type == .file do
      reject "missing_input" s!"Expected a regular SDK input at {src}"
  return files

def install (rt : Runtime) (dst : FilePath) (modelLaws := false) : IO Json := do
  if rt.installed then reject "invalid_input" "Run install from the build tree"
  if ← dst.pathExists then reject "invalid_input" "Choose a new installation directory"
  let files ← rt.packageFiles modelLaws
  IO.FS.createDirAll (dst/"bin")
  let copyExecutable (src out : FilePath) : IO Unit := do
    discard <| IO.Process.run {cmd := "cp", args := #["--", src.toString, out.toString]}
  copyExecutable (← IO.appPath) (dst/"bin/theseus")
  for (src, rel) in files do
    let out := dst / rel
    IO.FS.createDirAll (out.parent.getD ".")
    if src.extension == some "sh" then copyExecutable src out
    else IO.FS.writeBinFile out (← IO.FS.readBinFile src)
  return status "installed" [("path",js (← IO.FS.realPath (dst/"bin/theseus")).toString)]

end Theseus.Terminal
