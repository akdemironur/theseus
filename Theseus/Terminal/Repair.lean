import Theseus.Terminal.Feedback

/-! Discovery runs in a separate process. Each proposed claim has its own
    project directory, lock and replay. The original proof may still be open. -/
namespace Theseus.Terminal.Repair
open Lean System

def commands := ["repairability", "localize", "requirements", "grouping"]

structure Options where
  request : Option String := none
  out : Option String := none
  editable : List String := []
  depth : Nat := 256
  arity : Nat := 4
  nodes : Nat := 200000

def Options.set (o : Options) (flag value : String) : IO Options := do
  if value.isEmpty || value.startsWith "--" then reject "invalid_input" s!"Missing value for {flag}"
  match flag with
  | "--request" => return {o with request := some value}
  | "--out" => return {o with out := some value}
  | "--editable" =>
    if o.editable.contains value then reject "invalid_input" s!"Repeated --editable {value}"
    return {o with editable := o.editable ++ [value]}
  | "--depth" | "--arity" | "--nodes" =>
    let some n := value.toNat? | reject "invalid_input" s!"Expected a number for {flag}"
    if flag == "--arity" && n > 7 then reject "invalid_input" "Use --arity 0..7"
    return if flag == "--depth" then {o with depth := n}
      else if flag == "--arity" then {o with arity := n} else {o with nodes := n}
  | _ => reject "invalid_input" s!"Unexpected argument {flag}. Run theseus help."

private def probe := "import Imported\nimport Theseus.Repairability.Emit\n\n" ++
  "def main : IO Unit := do\n" ++
  "  let req ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile \"request.json\"))\n" ++
  "  let answer ← Theseus.Repairability.emit App.program App.symbol req\n" ++
  "  IO.println answer.compress\n"

private def discover (p : Project) (query : Json) (timeout : Nat) : IO Json :=
    IO.FS.withTempDir fun work => do
  let b : Build := { rt := p.rt, dir := p.dir, work, tools := "", cache := none, timeout }
  let (b, ok) ← b.compile "Imported" p.code
  unless ok do reject "lean_error" "Could not import target" [("diagnostics", field b.messages "Imported")]
  write (work/"request.json") query
  save (work/"Probe.lean") probe
  let r ← b.run p.rt.lean.toString #["-j1", "--run", "Probe.lean"]
  unless r.exitCode == 0 do
    reject "rejected" "Repair discovery failed" [("log",js (r.stdout ++ r.stderr))]
  let .ok j := Json.parse r.stdout
    | reject "rejected" "Invalid discovery response" [("log",js (r.stdout ++ r.stderr))]
  return j

private def summary (r : Json) :=
  without r ["spec","proof","reports","lock","trust","boundary","replayed",
    "statement","theorem","kernel_ms","directory","translation","bundle","summaryTrusted"]

private def has (j : Json) (k : String) := (j.getObjVal? k).isOk

/-- There is no top-level theorem for localization. The CLI only checks
    each proposed subclaim. A subprocess cannot supply its own receipts. -/
private def validate (mode : String) (r : Json) : IO Unit := do
  let code := str r "status"
  if ["invalid_input","unsupported"].contains code then reject code (str r "message")
  if ["lock","trust","boundary","replayed","theorem","bundle"].any (has r) then
    reject "rejected" "Unexpected verification data in a discovery response"
  if code == "unknown" || code == "analyzed" then
    if ["proof","spec","candidateSource"].any (has r) then
      reject "rejected" "An inconclusive report or summary cannot carry a certificate"
    if code == "unknown" && !has r "reports" && !has r "mandatory" then return
    unless mode == "localize" && code == "analyzed" && !(rows r "reports").isEmpty do
      reject "rejected" "Expected a nonempty list of localization results"
    let .ok names := fromJson? (α := List String) (field r "mandatory")
      | reject "rejected" "Expected a list of mandatory function keys"
    unless names.eraseDups == names && names.all (!·.isEmpty) do
      reject "rejected" "Expected distinct, nonempty function keys"
    return
  let allowed := if mode == "grouping" then ["grouping_limit"]
    else if mode == "requirements" then ["minimum_information"]
    else if mode == "repairability" then ["impossible","verified_repair"] else []
  unless allowed.contains code && !has r "reports" && !has r "mandatory" &&
      !(str r "spec").isEmpty && !(str r "proof").isEmpty do
    reject "rejected" "Missing proof or unexpected discovery outcome"
  if has r "candidateSource" && (code != "verified_repair" || (str r "candidateSource").isEmpty) then
    reject "rejected" "Unexpected C++ preview without a verified replacement"

-- Pin the optional human-readable C++ preview to the proposed contract.
-- This detects changed bytes. The statement itself refers to the AST.
private def candidateMarker := "-- Candidate preview SHA-256 "

def checkPreview (dir : FilePath) : IO Unit := do
  let cpp := dir/"candidate.cpp"
  let spec ← IO.FS.readFile (dir/"Spec.lean")
  let marks := (spec.splitOn "\n").filter (·.startsWith candidateMarker)
  if ← cpp.pathExists then
    unless marks == [candidateMarker ++ (← objectHash cpp)] do
      reject "stale" "The C++ preview differs from the generated contract"
  else if !marks.isEmpty then reject "stale" "Missing candidate.cpp"

private def check (p : Project) (r : Json) (timeout : Nat) : IO Json := do
  let publicData := summary r
  if str r "status" == "unknown" then return publicData
  let preview := str r "candidateSource"
  save (p.dir/"Imported.lean") p.code
  write (p.dir/"source.json") p.decl
  let contract ← if preview.isEmpty then pure (str r "spec")
    else pure (str r "spec" ++ "\n" ++ candidateMarker ++ (← sha preview) ++ "\n")
  save (p.dir/"Spec.lean") contract
  save (p.dir/"Proof.lean") (str r "proof")
  -- A rejected certificate, exhausted budget or failed elaboration stops
  -- the entire request. Only discovery can explicitly report "unknown".
  let locked ← p.check "lock" true timeout
  unless str locked "status" == "locked" do throw (IO.userError locked.compress)
  let checked ← p.check "trust" true timeout (expectedLock := some (str locked "lock"))
  unless str checked "status" == "verified" do throw (IO.userError checked.compress)
  let fields := ["lock","trust","boundary","replayed","statement","theorem","kernel_ms"]
  return publicData.mergeObj (obj (fields.map fun key => (key, field checked key)))

private def requireNew (dst : FilePath) : IO Unit := do
  if ← dst.pathExists then reject "invalid_input" s!"Choose a new --out directory. {dst} already exists."

def run (p : Project) (mode : String) (o : Options) (timeout : Nat) : IO Json :=
    IO.FS.withTempDir fun dir => do
  if mode == "repairability" && o.editable.isEmpty then
    reject "invalid_input" "Use --editable NAME to select a function body"
  if let some out := o.out then requireNew out
  let path := (o.request.map FilePath.mk).getD (p.dir/"repair.json")
  let snap ← p.snapshot
  let request ← read path
  unless request.getObj?.isOk do reject "invalid_input" "Expected a repair request object"
  let query := obj [("mode",js mode), ("source",p.decl), ("editable",toJson o.editable),
    ("depth",toJson o.depth), ("arity",toJson o.arity), ("nodes",toJson o.nodes), ("request",request)]
  let proposed ← discover p query timeout
  let current := do
    p.current snap
    unless (← read path) == request do reject "stale" "Repair request changed during search"
  current
  validate mode proposed
  let multiple := has proposed "reports"
  let items := if multiple then rows proposed "reports" else #[proposed]
  if multiple then items.forM (validate "repairability")
  let sub (root : FilePath) (i : Nat) := if multiple then root / toString i else root
  let mut results := #[]
  for item in items, i in [:items.size] do
    let checked ← check {p with dir := sub dir i} item timeout
    let checked := if o.out.isSome && str checked "status" != "unknown" then
        checked.setObjVal! "bundle" (js (if multiple then toString i else "."))
      else checked
    results := results.push (checked.setObjVal! "translation" (js p.revision))
  let report := if multiple then
      (summary proposed).mergeObj (obj [("reports",.arr results),("summaryTrusted",toJson false),
        ("message",js ("Untrusted localization summary. Review the individual contracts. " ++
          str proposed "message"))])
    else results[0]!
  current
  let report := (report.mergeObj p.summary).mergeObj (obj [("mode",js mode),
    ("requestHash",js (← sha request.compress)),("selectors",toJson o.editable)])
  let some dst := o.out | return report
  let dst := FilePath.mk dst
  requireNew dst
  IO.FS.createDirAll (dst.parent.getD ".")
  IO.FS.createDir dst
  for r in results, i in [:results.size] do
    if str r "status" == "unknown" then continue
    for f in ["Imported.lean","source.json","Spec.lean","Proof.lean","contract.lock.json"] do
      save (sub dst i / f) (← IO.FS.readFile (sub dir i / f))
    if str r "status" == "verified_repair" && !(str r "candidateSource").isEmpty then
      save (sub dst i / "candidate.cpp") (str r "candidateSource")
  write (dst/"repair.json") request
  write (dst/"query.json") query
  write (dst/"report.json") report
  return report.setObjVal! "directory" (js (← IO.FS.realPath dst).toString)

def display (r : Json) : IO Unit := do
  let dir := str r "directory"
  let nested := rows r "reports"
  let items := if nested.isEmpty then #[r] else nested
  if !nested.isEmpty then
    IO.println s!"  Suggested mandatory edits  {(field r "mandatory").compress}"
    for detail in rows r "details" do
      if let .ok line := detail.getStr? then IO.println s!"  {line}"
  for item in items, i in [:items.size] do
    if !nested.isEmpty then IO.println s!"[{i}] {str item "status"}  {str item "message"}"
    for detail in rows item "details" do
      if let .ok line := detail.getStr? then IO.println s!"  {line}"
    if str (field item "trust") "replay" == "empty-kernel" then
      IO.println "  Empty-kernel replay passed"
      if !nested.isEmpty then IO.println s!"  Contract lock {str item "lock"}"
      if !dir.isEmpty then
        let path := if nested.isEmpty then FilePath.mk dir else FilePath.mk dir / toString i
        IO.println s!"  Review {path / "Spec.lean"}"
        if str item "status" == "verified_repair" && !(str item "candidateSource").isEmpty then
          IO.println s!"  Review {path / "candidate.cpp"} separately. The proof covers the modeled replacement."
  if items.any (fun item => str (field item "trust") "replay" == "empty-kernel") then
    if dir.isEmpty then IO.println "Use --out NEW_DIRECTORY to save the generated contract and proof"
    else IO.println "After reviewing the contract, run theseus trust --bundle DIRECTORY --expect-lock DIGEST"
  if !(str r "translation").isEmpty then IO.println s!"Translation {str r "translation"}"

end Theseus.Terminal.Repair
