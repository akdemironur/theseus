import Lean

/-! Single-command diagnostics for the incremental comparison. Search markers
are observational only. No term or search result is stored by this module. -/
open Lean Elab Command

namespace CommandCost

private structure Interval where
  phase : String
  start : Nat
  stop : Nat
  ok : Bool
  deriving ToJson

private structure Session where
  tid : UInt64
  spans : IO.Ref (Array Interval)
  invalid : IO.Ref Bool
  labels : IO.Ref (Array String)

-- SaveState/restore is allowed to undo proof work but must never erase its cost.
-- This cell is occupied for just one synchronous command in an isolated process.
private initialize current : IO.Ref (Option Session) ← IO.mkRef none

private def record (s : Session) (event : Interval) : BaseIO Unit := do
  if (← IO.getTID) != s.tid || event.stop < event.start then
    s.invalid.set true
  s.spans.modify (·.push event)

section
variable {m : Type → Type} [Monad m] [MonadFinally m] [MonadLiftT BaseIO m] {α : Type}

private def measure (phase : String) (body : m α) : m α := do
  let some s ← (current.get : BaseIO _) | return ← body
  let begin ← IO.getNumHeartbeats
  Prod.fst <$> MonadFinally.tryFinally' body fun result => do
    let stop ← IO.getNumHeartbeats
    record s ⟨phase, begin, stop, result.isSome⟩

/-- Bound just the candidate enumeration or alternative search. -/
def search (body : m α) := measure "search" body
/-- Keep validation in the elaboration counter. -/
def validation (body : m α) := measure "validation" body
def dependency (body : m α) := measure "dependency" body
def replay (body : m α) := measure "replay" body
def setup (body : m α) := measure "setup" body

end

-- Lean's Kernel node is created *inside* Lean.addDecl. The profiler in
-- useHeartbeats mode stores the raw counter readings as exact small doubles.
private def reading (x : Float) : Option Nat := do
  let n := x.toUInt64.toNat
  guard (n < 2^53 && n.toFloat == x)
  return n

private def kernel? : MessageData → Option (Interval × MessageData)
  | .withContext _ m | .withNamingContext _ m | .tagged _ m => kernel? m
  | .trace data msg children => do
    guard (data.cls == `Kernel && children.isEmpty)
    return (⟨"checking", ← reading data.startTime, ← reading data.stopTime,
             data.result? == some .success⟩, msg)
  | _ => none

-- `trace.Kernel` forces this one trace class to be retained even though
-- the general profiler threshold is higher than every supported reading.
private def profile (o : Options) : Options :=
  o.setBool `trace.profiler true |>.setBool `trace.profiler.useHeartbeats true
    |>.setBool `trace.Kernel true |>.set `trace.profiler.threshold (2^53 : Nat)

private def collect (s : Session) (old : TraceState) : CoreM Unit := do
  let traces ← getTraces
  setTraceState old
  for entry in traces do
    if let some (span, msg) := kernel? entry.msg then
      record s span
      let text ← msg.toString
      s.labels.modify (·.push text)
    else
      s.invalid.set true

private def install (s : Session) (th : TheoremVal) : CoreM Unit := do
  let old ← getTraceState
  resetTraceState
  try
    withOptions profile (addDecl (.thmDecl th))
  finally
    collect s old
  let some (.thmInfo actual) := (← getEnv).checked.get.find? th.name
    | throwError "checked theorem missing {th.name}"
  unless actual.type.equal th.type && actual.value.equal th.value do
    throwError "changed theorem {th.name}"

private def unionSize (xs : Array Interval) : Nat := Id.run do
  let mut last := 0
  let mut total := 0
  for e in xs.toList.mergeSort (fun a b => a.start ≤ b.start) do
    total := total + (e.stop - max e.start last)
    last := max last e.stop
  return total

private def report (name : Name) (s : Session) (start stop : Nat) (ok : Bool) : BaseIO Json := do
  let xs ← s.spans.get
  let spans (kind : String) := xs.filter (·.phase == kind)
  let amount (kind : String) := unionSize (spans kind)
  let total := stop - start
  let searchHB := amount "search"
  let kernelHB := amount "checking"
  let installs := spans "install"
  let exprs := spans "expression"
  let checks := spans "checking"
  let inside (outer inner : Interval) :=
    outer.start ≤ inner.start && inner.stop ≤ outer.stop
  let charged := unionSize (spans "search" ++ spans "checking")
  let split := ok && !(← s.invalid.get) && (← IO.getTID) == s.tid &&
    start < stop && xs.all (fun w => start ≤ w.start && w.start ≤ w.stop && w.stop ≤ stop) &&
    installs.size == 1 && exprs.size == 1 && kernelHB > 0 &&
    checks.all (fun w => w.ok && w.stop > w.start &&
      (installs ++ exprs).any (fun i => i.ok && inside i w)) &&
    (checks.filter fun w => installs.any (inside · w)).size == 1 &&
    kernelHB == checks.foldl (fun acc e => acc + (e.stop - e.start)) 0 &&
    charged == searchHB + kernelHB && charged ≤ total
  return Json.mkObj [("schema", "theseus.command-cost/2"), ("name", toJson name), ("ok", toJson ok),
    ("split", toJson split), ("start", toJson start), ("stop", toJson stop),
    ("raw", toJson total), ("kernelLabels", toJson (← s.labels.get)), ("intervals", toJson xs), ("search", toJson searchHB),
    ("checking", if split then toJson kernelHB else .null),
    ("elaboration", if split then toJson (total - charged) else .null),
    ("validation", toJson (amount "validation")), ("dependency", toJson (amount "dependency")),
    ("replay", toJson (amount "replay")), ("setup", toJson (amount "setup"))]

private def expression (name : Name) (typeStx valueStx : Syntax) : TermElabM TheoremVal :=
  Term.withDeclName name <| Term.withoutErrToSorry <| Term.withoutAutoBoundImplicit do
    let type ← Term.elabType typeStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    unless ← Meta.isProp type do throwError "expected a proposition"
    let proof ← Term.elabTermEnsuringType valueStx (some type)
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    let type ← instantiateMVars type
    for e in [type, proof] do
      if e.hasMVar || e.hasLevelParam || e.hasFVar || e.hasLooseBVars || e.hasSorry then
        throwError "expected a closed monomorphic statement and proof"
    return { name, levelParams := [], type, value := proof }

private def elaborate (s : Session) (name : Name) (ty value : Syntax) : TermElabM TheoremVal := do
  let old ← getTraceState
  resetTraceState
  try
    withOptions profile (expression name ty value)
  finally
    collect s old

-- Every accepted interval must account for a distinct new checked local
-- theorem. In particular a same-name trace cannot discharge a missing entry.
private def reconcile (s : Session) (before after : Environment) : CoreM Unit := do
  let old := before.checked.get.constants.map₂
  let now := after.checked.get.constants.map₂
  let mut expected := #[]
  for (n, c) in now.toList do
    if (old.find? n).isSome then continue
    let .thmInfo v := c | s.invalid.set true; continue
    if v.value.hasSorry then s.invalid.set true
    let text ← (m!"typechecking declarations {[n]}").toString
    expected := expected.push text
  let observed ← s.labels.get
  if expected.size == 0 || expected.toList.eraseDups.length != expected.size ||
      expected.toList.mergeSort != observed.toList.mergeSort then
    s.invalid.set true

/-- Use explicit ∀ binders in a closed statement. No declaration modifiers. -/
elab "cost_theorem " n:ident " : " ty:term " := " body:term : command => do
  let start ← IO.getNumHeartbeats
  let name := (← getCurrNamespace) ++ n.getId
  let opts ← getOptions
  unless (← IO.getEnv "LEAN_NUM_THREADS") == some "1" && !Elab.async.get opts do
    throwError "cost_theorem requires LEAN_NUM_THREADS=1 and -DElab.async=false"
  if debug.skipKernelTC.get opts || opts.hasTrace || (← current.get).isSome then
    throwError "unsupported checker, tracing or nested command configuration"
  let s : Session := ⟨← IO.getTID, ← IO.mkRef #[], ← IO.mkRef false, ← IO.mkRef #[]⟩
  current.set (some s)
  let action : CommandElabM Unit := do
    let before ← getEnv
    let th ← measure "expression" <| liftTermElabM (elaborate s name ty body)
    if (← get).messages.hasErrors then throwError "proof elaboration reported errors"
    liftCoreM <| measure "install" (install s th)
    liftCoreM <| reconcile s before (← getEnv)
  Prod.fst <$> MonadFinally.tryFinally' action fun result => do
    let stop ← IO.getNumHeartbeats
    current.set none
    let row ← report name s start stop result.isSome
    IO.println row.compress

end CommandCost
