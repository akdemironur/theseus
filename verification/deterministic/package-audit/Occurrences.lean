import Lean.Replay
import Lean.Util.FoldConsts

/-! Inventory physical declarations of a verified source package. Read the
    private-level import graph only for resolution. For each repeated
    theorem check its own payload against its own module's imports, never
    the aggregate graph. The ordinary replay column predicts a disposition
    and grants no credit for a submitted or acknowledged declaration. -/
open Lean System

namespace PackageOccurrences

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def digest (p : FilePath) : IO String := do
  let result ← IO.Process.binOutput { cmd := "sha256sum" } (some (← IO.FS.readBinFile p))
  let some output := String.fromUTF8? result.stdout | throw (IO.userError "bad sha256sum")
  let h := (output.take 64).toString
  require (result.exitCode == 0 && h.length == 64 && h.toList.all Char.isHexDigit)
    "sha256sum failed"
  return h

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

private def identical (a b : ConstantInfo) : Bool :=
  a == b && a.type.equal b.type &&
    match a.value? true, b.value? true with
    | none, none => true
    | some x, some y => x.equal y
    | _, _ => false

private def matching (a b : TheoremVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.all == b.all &&
    a.type == b.type && a.type.equal b.type

private def disposition (c : ConstantInfo) (prior : Option Name) : String :=
  if c.isUnsafe then "skip-unsafe"
  else if c.isPartial then "skip-partial"
  else if prior.isSome then "skip-duplicate"
  else match c with
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
    | _ => "submit"

private structure Command where
  cmd : String
  args : List String
  cwd : String
  LEAN_PATH : String
  deriving FromJson

private def request (out : FilePath) : IO (Array Name) := do
  let cmd : Command ← IO.ofExcept <| (Json.parse
    (← IO.FS.readFile (out / "logs/replay/command.json"))).bind fromJson?
  require (cmd.cwd == out.toString && cmd.cmd == "leanchecker") "wrong replay invocation"
  let "-v" :: "PackageAudit" :: rest := cmd.args
    | throw (IO.userError "expected the full verified package schedule")
  let names := ("PackageAudit" :: rest).map String.toName
  require (names.eraseDups.length == names.length && !rest.isEmpty &&
    rest.all fun n => n.toName.toString == n && (n.splitOn ".").all fun c =>
      c.toList.head?.any Char.isAlpha && c.toList.all fun t => t.isAlphanum || t == '_')
    "invalid replay module list"
  let roots := [out / "proofs",out / "native",out / "witness"]
  let paths := (cmd.LEAN_PATH.splitOn ":").map FilePath.mk
  let available ← searchPathRef.get
  require (paths == roots ++ available.eraseDups &&
    paths.eraseDups.length == paths.length && paths.all (·.isAbsolute)) "unexpected search path"
  -- Leave package roots out of the search path while compiling this
  -- observer. Install only the canonical output roots in front of the
  -- pinned Lake roots, after comparing with the recorded replay order.
  searchPathRef.set paths
  return names.toArray

private structure ObjectFile where
  name : Name
  file : FilePath
  hash : String

private structure Root extends ObjectFile where
  index : Nat
  data : ModuleData

private def objects (out : FilePath) (names : Array Name) : IO (Array ObjectFile) :=
  names.mapM fun name => do
    let file ← findOLean name
    let leaf := (name.toString.replace "." "/") ++ ".olean"
    require (["proofs","native","witness"].any (fun d => file == out / d / leaf) &&
      (← IO.FS.realPath file) == file) s!"indirect or external package object {name}"
    for level in [OLeanLevel.server, OLeanLevel.private] do
      require (!(← (level.adjustFileName file).pathExists)) s!"unsupported split object {name}"
    return ⟨name,file,← digest file⟩

private def roots (files : Array ObjectFile) (env : Environment) : IO (Array Root) := do
  let h := env.header
  require (h.trustLevel == 0 && h.isModule && h.moduleNames.size == h.moduleData.size &&
    h.modules.all fun m => m.hasData && m.importAll && m.irPhases == .all)
    "unexpected environment or incomplete private import graph"
  let mut result := #[]
  for obj in files do
    let name := obj.name
    let some idx := h.moduleNames.idxOf? name | throw (IO.userError s!"missing import {name}")
    let data := h.moduleData[idx]!
    require (!data.isModule && data.constNames == data.constants.map (·.name))
      s!"changed or unsupported object {name}"
    let mut seen : NameSet := {}
    for n in data.constNames do
      require (!seen.contains n) s!"duplicate local name {name}/{n}"
      seen := seen.insert n
    result := result.push ⟨obj,idx,data⟩
  let some audit := result[0]? | throw (IO.userError "missing audit module")
  let actual := audit.data.imports.map (·.module)
  let names := files.map (·.name)
  require (actual == #[`Init,`Init] ++ names.extract 1 names.size) "different audit import list"
  return result

/-- A slot is physical, even when another occurrence of the same name
    has a definitionally equal type or a byte-identical proof. -/
private abbrev Slot := Nat × Nat
private abbrev Index := Std.HashMap Name (Array Slot)

private def inventory (env : Environment) (localRoots : Array Root) : IO Index := do
  let mut index : Index := {}
  let mut printed : Std.HashMap String Name := {}
  for r in localRoots do
    for n in r.data.constNames do
      if let some prior := printed[n.toString]? then
        require (prior == n) s!"ambiguous printed name {n}"
      printed := printed.insert n.toString n
      index := index.insert n #[]
  for data in env.header.moduleData, m in [:env.header.moduleData.size] do
    for n in data.constNames, i in [:data.constNames.size] do
      if let some slots := index[n]? then
        require (data.constants[i]!.name == n) s!"misaligned name {n}"
        index := index.insert n (slots.push (m,i))
  return index

/-- A single exact theorem payload submitted to the kernel, with no use
    of the replay API's duplicate shortcut. If the name was already
    present, freshen only the binding and its singleton group. Eliminate
    references to the old binding, including indirect ones. -/
private def checkOne (base : Kernel.Environment) (t : TheoremVal) (i : Nat) : IO Unit := do
  require (t.all == [t.name]) s!"non-singleton theorem group {t.name}"
  let original := base.find? t.name
  let n := if original.isSome then Name.num `_packageOccurrence i else t.name
  require ((base.find? n).isNone) s!"fresh name occupied {n}"
  let mut todo := (ConstantInfo.thmInfo t).getUsedConstantsAsSet.toList
  let mut seen : NameSet := {}
  while let a :: more := todo do
    todo := more
    if seen.contains a then continue
    seen := seen.insert a
    require (a != t.name && a != n) s!"recursive duplicate {t.name}"
    let some info := base.find? a | throw (IO.userError s!"non-import dependency {a} of {t.name}")
    if let .axiomInfo _ := info then
      require ([`propext,`Classical.choice,`Quot.sound].contains a) s!"unexpected axiom {a}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some value := info.value? true then todo := value.getUsedConstants.toList ++ todo
    if let .inductInfo ind := info then todo := ind.ctors ++ todo
  let payload := {t with name := n, all := [n]}
  let .ok child := base.addDeclCore 0 0 (.thmDecl payload) (cancelTk? := none)
    | throw (IO.userError s!"kernel rejected duplicate body {t.name}")
  require ((child.find? n).any (identical (.thmInfo payload))) s!"different checked body {n}"
  -- The very same type and base must reject a deliberately wrong body.
  -- A duplicate shortcut, unknown dependency or timeout is not a pass.
  let bad := {payload with value := mkConst `Nat.zero}
  let .error (.declTypeMismatch ..) := base.addDeclCore 0 0 (.thmDecl bad) (cancelTk? := none)
    | throw (IO.userError s!"bad-body control failed for {t.name}")

/-- Build the same private import base as LeanChecker.replayFromImports.
    Only integer coordinates into the long-lived aggregate escape this
    function. As in LeanChecker, release the temporary mapped regions
    after all checks, without loading extensions or retaining any imported
    terms. No package declarations are added to the parent environment. -/
private unsafe def isolated (r : Root) (indices : Array Nat) (aggregate : Array Name) :
    IO (Std.HashMap Nat (Option Nat)) := do
  if indices.isEmpty then return {}
  let (_, state) ← importModulesCore r.data.imports |>.run
  let env ← finalizeImport state r.data.imports {} 0 false false (isModule := true)
  try
    let base := env.toKernelEnv
    require (env.header.trustLevel == 0 && env.header.imports == r.data.imports &&
      (env.header.modules.all fun m => m.hasData && m.importAll && m.irPhases == .all) &&
      !env.header.moduleNames.contains r.name) s!"bad isolated base for {r.name}"
    let mut result := {}
    for i in indices do
      let .thmInfo t := r.data.constants[i]!
        | throw (IO.userError s!"non-theorem duplicate in {r.name} at {i}")
      let prior ← match base.find? t.name with
        | none => pure none
        | some (.thmInfo old) => do
          require (matching t old) s!"incompatible isolated shadow {t.name}"
          let some m := base.getModuleIdxFor? t.name | throw (IO.userError "unresolved prior")
          let some index := aggregate.idxOf? env.header.moduleNames[m.toNat]!
            | throw (IO.userError "prior absent from aggregate")
          pure (some index)
        | _ => throw (IO.userError s!"non-theorem prior {t.name}")
      checkOne base t i
      result := result.insert i prior
    return result
  finally
    env.freeRegions

private unsafe def reportModule (env : Environment) (index : Index) (r : Root) : IO Json := do
  let names := env.header.moduleNames
  let physical := fun (s : Slot) => (names[s.1]!,s.2)
  let repeated := (Array.range r.data.constants.size).filter fun i =>
    (index.getD r.data.constNames[i]! #[]).size > 1
  let checks ← isolated r repeated names
  let mut constants := #[]
  for c in r.data.constants, i in [:r.data.constants.size] do
    let some owners := index[c.name]? | throw (IO.userError "missing occurrence")
    let some first := owners[0]? | throw (IO.userError "missing owner")
    let some origin := env.getModuleIdxFor? c.name | throw (IO.userError "missing origin")
    let some actual := env.checked.get.find? c.name | throw (IO.userError "unresolved name")
    require (first.1 == origin.toNat && owners.contains (r.index,i)) s!"wrong origin {c.name}"
    let mut same := #[]
    for slot in owners do
      let payload := env.header.moduleData[slot.1]!.constants[slot.2]!
      if owners.size > 1 then
        let .thmInfo a := payload | throw (IO.userError s!"duplicate is not theorem {c.name}")
        let .thmInfo b := actual | throw (IO.userError s!"not a theorem {c.name}")
        require (matching a b) s!"incompatible aggregate shadow {c.name}"
      if identical payload actual then same := same.push slot
    require (same.contains owners.back!) s!"unexpected winner {c.name}"
    let prior := (checks.getD i none).map (names[·]!)
    if let some m := prior then
      require (owners.any fun item => names[item.1]! == m) s!"unseen isolated prior {m}"
    require (checks.contains i == (owners.size > 1)) s!"missing duplicate check {c.name}"
    constants := constants.push <| Json.mkObj [
      ("index",toJson i), ("name",toJson c.name), ("kind",toJson (kind c)),
      ("unsafe",toJson c.isUnsafe), ("partial",toJson c.isPartial),
      ("hasValue",toJson (c.hasValue true)), ("origin",toJson names[first.1]!),
      ("originIndex",toJson first.2), ("owners",toJson (owners.map physical)),
      ("matches",toJson (same.map physical)), ("identical",toJson (identical c actual)),
      ("prior",toJson prior), ("disposition",toJson (disposition c prior)),
      ("check",if checks.contains i then "duplicate-checked" else "metadata")]
  return Json.mkObj [("module",toJson r.name), ("file",toJson r.file.toString),
    ("sha256",toJson r.hash), ("imports",toJson (r.data.imports.map (·.module))),
    ("numConstants",toJson constants.size), ("constants",toJson constants)]

unsafe def run (out : FilePath) : IO Unit := do
  require (out.isAbsolute && (← IO.FS.realPath out) == out) "canonical output path required"
  let names ← request out
  let inputs ← objects out names
  let imports := #[{module := `PackageAudit : Import}]
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  let files ← roots inputs env
  let index ← inventory env files
  let modules ← files.mapM (reportModule env index)
  for obj in inputs do
    require ((← digest obj.file) == obj.hash) s!"object changed while reading {obj.name}"
  IO.println (Json.mkObj [("schema","theseus.package.occurrences/1"),
    ("output",toJson out.toString),("modules",toJson modules),("ordinaryCredits",toJson 0)]).compress

end PackageOccurrences

unsafe def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected one verified package output directory")
  initSearchPath (← findSysroot)
  PackageOccurrences.run out
