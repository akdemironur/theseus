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

def Runtime.doctor (rt : Runtime) : IO Json := do
  let version (cmd : String) : IO String := do
    try IO.Process.run {cmd, args := #["--version"]}
    catch _ => reject "missing_input" s!"Cannot run {cmd} --version. Check the installation and PATH."
  for cmd in ["sha256sum","timeout","diff"] do discard (version cmd)
  let clang ← version "clang++-22"
  unless clang.contains "version 22." && clang.contains "Target: x86_64" do
    reject "unsupported" s!"Expected x86-64 Clang 22, found {clang}"
  let modules := ["Framework.Inspect","Framework.ScalarInfer","Framework.VCMode",
    "Framework.UnaryCall","Framework.MutableInfer","Framework.InvokePlan","Framework.Playback",
    "Library.Direct","Library.Dynamic.Rules","Library.Execution","Library.Ring.Observers",
    "Library.Unique.Target","Logic.Normal"]
  let imports := String.join (modules.map fun name => s!"import Theseus.{name}\n")
  let probe ← IO.Process.output {cmd := rt.lean.toString, args := #["--stdin"], env := rt.env}
    (some imports)
  unless probe.exitCode == 0 do
    reject "missing_input" s!"Incompatible SDK or package. Reinstall. {probe.stdout}{probe.stderr}"
  return status "ready" [("lean",js rt.version),("clang",js clang),("installed",toJson rt.installed),
    ("paths",toJson (rt.paths.map toString)),("root",js rt.root.toString)]

def artifacts (dir : FilePath) : IO (Array FilePath) := do
  return ((← dir.walkDir).filter (fun p => ["olean","private","server","ir","sig"].contains
    (p.extension.getD ""))).qsort (fun x y => x.toString < y.toString)

def Runtime.toolId (rt : Runtime) (strong : Bool) : IO String := do
  let mut ps := #[← IO.appPath,rt.lean,(rt.lean.parent.getD ".")/"leanchecker"]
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

def install (rt : Runtime) (dst : FilePath) : IO Json := do
  if rt.installed then reject "invalid_input" "Run install from the build tree"
  if ← dst.pathExists then reject "invalid_input" "Choose a new installation directory"
  discard rt.doctor
  IO.FS.createDirAll (dst/"bin")
  let copy (src out : FilePath) : IO Unit := do
    IO.FS.createDirAll (out.parent.getD ".")
    discard <| IO.Process.run {cmd := "cp",args := #["--",src.toString,out.toString]}
  copy (← IO.appPath) (dst/"bin/theseus")
  copy (rt.root/"lean-toolchain") (dst/"lean-toolchain")
  copy (rt.root/"lake-manifest.json") (dst/"lake-manifest.json")
  for dir in rt.paths do
    for path in ← artifacts dir do
      let rel := (path.toString.drop (dir.toString.length+1)).toString
      let out := dst/"lib/lean"/rel
      IO.FS.createDirAll (out.parent.getD ".")
      IO.FS.writeBinFile out (← IO.FS.readBinFile path)
  for name in ["examples/terminal","docs"] do
    IO.FS.createDirAll (dst/name)
    discard <| IO.Process.run {cmd := "cp", args := #["-R","--",(rt.root/name).toString ++ "/.",(dst/name).toString]}
  return status "installed" [("path",js (← IO.FS.realPath (dst/"bin/theseus")).toString)]

end Theseus.Terminal
