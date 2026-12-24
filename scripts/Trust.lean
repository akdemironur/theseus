import Lean.Elab.ParseImportsFast
import Lean.Data.Json
import Lean.Replay

/-!
  Independent checker for an approved Theseus translation and specification.
  Run with the pinned Lean toolchain. This file imports no Theseus code.
  The standalone build runs project elaboration in child processes. The
  actual check reads their declarations without executing project hooks.
-/
open Lean System
namespace Trust

private abbrev obj := Json.mkObj
private abbrev field := Json.getObjValD

private def digest (input : String) : IO String := do
  let s ← IO.Process.run {cmd := "sha256sum"} (some input)
  return (s.take 64).toString

private def readJson (path : FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def origin (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"No origin for {n}"
  return env.header.moduleNames[idx.toNat]!

private def names (xs : NameSet) := (xs.toList.map Name.toString).mergeSort

structure Closure where
  decls : NameSet := {}
  modules : NameSet := {}
  axioms : NameSet := {}

/-- The statement follows definitions (including opaque values), but skips
    theorem proofs. Kernel replay additionally needs all those proofs and
    every member of a mutually defined inductive family. -/
private def collect (env : Environment) (roots : List Name) (proofs : Bool)
    (stopAtStep := false) : IO Closure := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut axioms : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    -- Step's own constructors mention .all, and the Policy inductive has
    -- both constructors. Neither establishes which policy the spec uses.
    if stopAtStep && (n == `Theseus.Step || n == `Theseus.Policy) then continue
    let some d := env.checked.get.find? n | throw <| IO.userError s!"Missing declaration {n}"
    modules := modules.insert (← origin env n)
    if let .axiomInfo _ := d then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw <| IO.userError s!"Unapproved assumption {n}"
      axioms := axioms.insert n
    if let .inductInfo i := d then todo := i.all ++ todo
    if d.isTheorem && !proofs then
      todo := d.type.getUsedConstants.toList ++ todo
    else
      todo := d.getUsedConstantsAsSet.toList ++ todo
  return ⟨seen, modules, axioms⟩

private def proofClosure (env : Environment) : IO Closure := do
  let some (.thmInfo thm) := env.checked.get.find? `App.result
    | throw <| IO.userError "Expected theorem App.result"
  unless thm.type.consumeMData == mkApp (mkConst `App.Claim) (mkConst `App.program) do
    throw <| IO.userError "Expected App.result : App.Claim App.program"
  -- The kernel reduces string literals through these implicit dependencies.
  collect env [`App.result, ``String.ofList, ``Char.ofNat, ``Eq] true

private def replay (env : Environment) (c : Closure) : IO Unit := do
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for n in c.decls do
    let some d := env.checked.get.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if d.isUnsafe || d.isPartial then throw <| IO.userError s!"Unchecked declaration {n}"
    -- The quotient primitive installs all four constants together.
    if let .quotInfo _ := d then continue
    constants := constants.insert n d
  let some quot := env.checked.get.find? ``Quot | throw <| IO.userError "Missing Quot"
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay (constants.insert ``Quot quot)
  for n in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, `App.result] do
    unless (fresh.find? n) == (env.checked.get.find? n) do
      throw <| IO.userError s!"Kernel mismatch for {n}"

-- Closed review list. A new SDK module does not enter the statement
-- boundary merely because it is outside Theseus.Logic or Framework.
private def modelModules : List String := [
  "Behavior", "Cleanup", "Control", "Dispatch", "Evaluation", "Float",
  "Initialization", "MemberReentry", "Memory", "ObjectReplacement",
  "ObjectStorage", "Operators", "Publication", "RollbackTrace", "Scalar",
  "Semantics", "Sequencing", "Syntax", "Unions", "Unwinding"]

private def model : Name → Bool
  | .str parent s => parent == `Theseus && modelModules.contains s
  | _ => false

private def allowed (n : Name) : Bool :=
  [`Imported, `Spec].contains n || [`Init, `Std].contains n.getRoot || model n

private def hashes (paths : List FilePath) : IO (List String) := do
  if paths.isEmpty then return []
  let out ← IO.Process.run {cmd := "sha256sum", args := #["--"] ++ paths.toArray.map toString}
  let lines := out.trimAscii.toString.splitOn "\n"
  unless lines.length == paths.length do throw <| IO.userError "Invalid artifact digest count"
  return lines.map fun line => (line.take 64).toString

/-- Bind module names to their installed kernel inputs, independently of
    proof helpers or the enclosing CLI binary. Include split module parts. -/
private def modelDigest (modules : List String) : IO String := do
  let mut files := []
  for n in modules do
    let base ← findOLean n.toName
    for level in [OLeanLevel.exported, .server, .private] do
      let path := level.adjustFileName base
      if level == .exported || (← path.pathExists) then
        files := ((n, path.fileName.getD ""), path) :: files
  let digests ← hashes (files.map Prod.snd)
  digest (toJson ((files.map Prod.fst).zip digests)).compress

private def checkOrigin (env : Environment) (n mod : Name) : IO Unit := do
  unless (← origin env n) == mod do throw <| IO.userError s!"Expected {n} in {mod}"

/-- Check imports, including unused ones, separately from a claim's dependencies. -/
private def checkModel : IO Json := do
  let env ← importModules #[{module := `Theseus.Behavior}] {}
  let imports := env.header.moduleNames.toList.filter fun n => ![`Init, `Std].contains n.getRoot
  let modules := (imports.map Name.toString).mergeSort
  unless modules == (modelModules.map ("Theseus." ++ ·)).mergeSort do
    throw <| IO.userError s!"Model imports differ from the reviewed set: {modules}"
  -- An import needs both review and a use in the execution model.
  let c ← collect env [`Theseus.Behavior.MustReach, `Theseus.RollbackTrace.observe] false
  let mut loaded := 0
  let mut used := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless model mod do continue
    unless c.modules.contains mod do
      throw <| IO.userError s!"Unused model import {mod}"
    loaded := loaded + data.constants.size
    for decl in data.constants do
      if c.decls.contains decl.name then used := used + 1
  return obj [("modules", toJson modules), ("model", toJson (← modelDigest modules)),
    ("declarations", toJson loaded), ("reachable", toJson used)]

def statement (env : Environment) : IO Json := do
  checkOrigin env `App.Claim `Spec
  checkOrigin env `App.program `Imported
  checkOrigin env `App.symbol `Imported
  let c ← collect env [`App.Claim, `App.program] false
  let used ← collect env [`App.Claim] false (stopAtStep := true)
  let mods := c.modules.toList
  let blocked := (mods.filter (!allowed ·) |>.map Name.toString).mergeSort
  let semantic := (mods.filter model |>.map Name.toString).mergeSort
  let required := [`Theseus.Step, `Theseus.Policy.all, `App.symbol]
  let missing := required.filter (!used.decls.contains ·)
  let profile := if blocked.isEmpty && missing.isEmpty then "semantic" else "library"
  return obj [("format", toJson "theseus.trust/v1"), ("profile", toJson profile),
    ("lean", toJson Lean.versionString), ("revision", toJson Lean.githash),
    ("model", toJson (← modelDigest semantic)), ("modules", toJson semantic),
    ("outside", toJson blocked), ("missing", toJson (missing.map Name.toString)),
    ("axioms", toJson (names c.axioms)), ("declarations", toJson c.decls.size)]

private def approved (path : FilePath) (expected : String) : IO Json := do
  let lock ← readJson path
  unless (← digest lock.compress) == expected do
    throw <| IO.userError "Contract lock differs from the supplied digest"
  unless field (field lock "boundary") "profile" == toJson "semantic" do
    throw <| IO.userError "This contract does not meet the semantic boundary"
  return lock

private def checkSources (dir : FilePath) (lock : Json) : IO Unit := do
  unless toJson (← digest (← IO.FS.readFile (dir / "Imported.lean"))) == field lock "translation" do
    throw <| IO.userError "Translation differs from approved lock"
  unless toJson (← IO.FS.readFile (dir / "Spec.lean")) == field lock "spec" do
    throw <| IO.userError "Spec.lean differs from approved lock"

private def objects (dir : FilePath) (lock : Json) : IO Unit := do
  for (mod, key) in [(`Imported, "elaboratedProgram"), (`Spec, "elaboratedSpec")] do
    let path ← findOLean mod
    unless (← IO.FS.realPath path) == (← IO.FS.realPath (dir / (mod.toString ++ ".olean"))) do
      throw <| IO.userError s!"Unexpected object path for {mod}"
    for level in [OLeanLevel.server, .private] do
      if ← (level.adjustFileName path).pathExists then
        throw <| IO.userError s!"Unexpected split application module {mod}"
    unless (← hashes [path]).map toJson == [field lock key] do
      throw <| IO.userError s!"Changed {mod} kernel input"

def check (dir : FilePath) (lock : Json) (review := false) : IO Json := do
  checkSources dir lock
  objects dir lock
  let env ← importModules #[{module := if review then `Spec else `Proof}] {}
  let report ← statement env
  unless report == field lock "boundary" do
    throw <| IO.userError "Semantic dependencies differ from the approved statement"
  let some (.defnInfo symbol) := env.checked.get.find? `App.symbol
    | throw <| IO.userError "Expected a generated App.symbol"
  unless symbol.value.consumeMData == mkStrLit (← IO.ofExcept ((field (field lock "selection") "key").getStr?)) do
    throw <| IO.userError "Imported symbol differs from the selected C++ declaration"
  let result := obj [("statement", report), ("translation", field lock "translation")]
  if review then return result.setObjVal! "review" (toJson "statement-only")
  checkOrigin env `App.result `Proof
  let c ← proofClosure env
  let tasks := field lock "tasks"
  if !tasks.isNull then
    for (name, _) in (← IO.ofExcept (field tasks "tasks").getObj?) do
      for root in ["Answers.", "TaskResults."] do
        unless c.decls.contains (root ++ name).toName do
          throw <| IO.userError s!"Missing task dependency {root}{name}"
  let start ← IO.monoMsNow
  replay env c
  let elapsed := (← IO.monoMsNow) - start
  let modules := c.modules.toList.filter fun n => ![`Init, `Std].contains n.getRoot
  return result.mergeObj <| obj [
    ("proof", obj [("modules", toJson ((modules.map Name.toString).mergeSort)),
      ("declarations", toJson c.decls.size), ("axioms", toJson (names c.axioms))]),
    ("replay", toJson "empty-kernel"), ("replay_ms", toJson elapsed)]

/-- Rebuild in isolation. Resolve application imports from source. Never
    consume a project's cached objects or the CLI's verification report. -/
private partial def build (src work : FilePath) (name : String) (stack : List String) : IO Unit := do
  if stack.contains name then throw <| IO.userError s!"Import cycle involving {name}"
  let file := name ++ ".lean"
  if ← (work / (name ++ ".olean")).pathExists then return
  let text ← IO.FS.readFile (src / file)
  IO.FS.writeFile (work / file) text
  let header ← parseImports' text file
  for imp in header.imports do
    let n := imp.module.toString
    if !["Init","Lean","Std","Theseus"].contains n &&
        n.toList.all (fun c => c.isAlphanum || c == '_') && (← (src / (n ++ ".lean")).pathExists) then
      build src work n (name :: stack)
  let path := String.intercalate ":" ((← searchPathRef.get).map toString)
  let out ← IO.Process.output {
    cmd := ((← findSysroot) / "bin/lean").toString,
    args := #["-j1", "-DmaxHeartbeats=25000000", "-DmaxRecDepth=8192", "-DwarningAsError=true",
      "-R", ".", "-o", name ++ ".olean", file], cwd := work, env := #[("LEAN_PATH", some path)]}
  unless out.exitCode == 0 do throw <| IO.userError s!"{file} failed\n{out.stdout}{out.stderr}"

def run (args : List String) : IO Json := do
  initSearchPath (← findSysroot)
  match args with
  | ["--model"] => checkModel
  | ["--statement"] => statement (← importModules #[{module := `Spec}] {})
  | ["--check", path, expected] => check (← IO.currentDir) (← approved path expected)
  | [src, expected] | ["--review", src, expected] =>
    let review := args.length == 3
    let src ← IO.FS.realPath src
    let lock ← approved (src / "contract.lock.json") expected
    checkSources src lock
    IO.FS.withTempDir fun work => do
      searchPathRef.modify (work :: ·)
      build src work "Imported" []
      build src work "Spec" []
      unless review do build src work "Proof" []
      return (← check work lock review).setObjVal! "lock" (toJson expected)
  | _ => throw <| IO.userError "Usage: lean --run scripts/Trust.lean [--review] TARGET_DIRECTORY REVIEWED_LOCK_DIGEST"

end Trust

def main (args : List String) : IO Unit := do
  IO.println (← Trust.run args).compress
