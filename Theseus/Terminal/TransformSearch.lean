import Theseus.Terminal.Counterexample
import Theseus.Terminal.TransformRefutation

/-! Bounded search on the live mutable translation. Never load the working
    proof. Only a fresh library lock, audit and replay can confirm a witness. -/
namespace Theseus.Terminal.Transform
open Lean System Counterexample

private def probeSource := include_str "TransformProbe.lean.in"

private def discover (p : Project) (kind : Transform) (scope : SearchScope)
    (fuel timeout : Nat) : IO Json := IO.FS.withTempDir fun work => do
  let b : Build := {rt := p.rt, dir := p.dir, work, tools := "", cache := none, timeout}
  let (b,ok) ← b.compile "Imported" p.code
  unless ok do reject "lean_error" "Failed to compile Imported" [("diagnostics",field b.messages "Imported")]
  -- The scalar in the model is ignored by the two-argument layout.
  let (op,compact) := match kind with
    | .keyed mode op => (op, compacts mode)
    | _ => (Query.CountWhere.Op.eq, false)
  let probe := (probeSource.replace "@COMPARISON@" (comparison op)).replace "@COMPACT@" (toString compact)
  let probe := (probe.replace "@KEYED@" (toString kind.isKeyed)).replace "@SORT@" (toString (kind == .sort012))
  let probe := probe.replace "@BOUNDARY@" (toString kind.returnsBoundary)
  let cells := match kind with
    | .update op => s!"Observations.exactCells (UpdateOp.output {updateId op} xs k)"
    | .mapped _ => s!"Observations.exactCells ({kind.voidUpdate} xs)"
    | _ => "Observations.unkeyed xs sort012"
  save (work/"TransformProbe.lean") (probe.replace "@CELLS@" cells)
  let (mode,items) := scope.args
  let r ← b.run b.rt.lean.toString #["--run","TransformProbe.lean",mode,toString fuel,items.compress]
  let .ok answer := Json.parse r.stdout
    | reject "lean_error" "Could not run transform search" [("log", js (r.stdout ++ r.stderr))]
  unless r.exitCode == 0 do reject "lean_error" "Transform search failed"
  return answer

private def certify (p : Project) (spec proof : String) (dir : FilePath) (timeout : Nat) : IO Json := do
  let derived ← lockEvidence p spec proof timeout dir
  unless str derived "status" == "locked" && str (field derived "boundary") "profile" == "library" do
    reject "rejected" "Expected a library refutation" [("diagnostics",field derived "diagnostics")]
  let digest := str derived "lock"
  let checked ← ({p with dir} : Project).check "verify" true timeout (expectedLock := some digest)
  unless str checked "status" == "verified" && str checked "lock" == digest do
    reject "rejected" "Refutation replay failed" [("diagnostics",field checked "diagnostics")]
  return obj [("refutationLock",js digest), ("boundary",field checked "boundary"),
    ("replayed",field checked "replayed"), ("theorem",field checked "theorem"), ("proof",js proof)]

def refute (p : Project) (digest : String) (opts : Counterexample.Options) (timeout : Nat) : IO Json :=
    withinBudget <| IO.FS.withTempDir fun dir => do
  if let some dst := opts.out then requireNew dst
  let fuel := opts.fuel.getD 512
  unless fuel ≤ 1024 do reject "invalid_input" "Use --fuel 1..1024 for a mutable call"
  let snap ← p.snapshot
  let (lock,source,_,spec) ← Query.checkedInputs p.rt p.dir digest "Reviewed" (library := true)
  let (live,fn) ← p.reselect
  let settings := fun decl => without (field decl "build") ["dependencies","preprocessedHash"]
  unless field lock "selection" == field (field p.cfg "targets") p.target && settings source == settings live.decl do
    reject "stale" "Selected declaration or build settings changed since the transform was reviewed"
  let (kind,roles,samples) ← reviewed spec live.decl fn
  if opts.inputs == .examples && samples.isEmpty then
    reject "invalid_input" "This reviewed spec has no examples. Omit --from-examples."
  let scope : SearchScope := match opts.inputs with
    | .examples => .examples samples
    | .boundaries => .boundaries kind.boundarySamples
    | .automatic => .bounded opts.maxLength kind.searchValues
    | .bounded => .bounded opts.maxLength opts.values
  let total := scope.size kind
  if total > 10000 then reject "invalid_input" "Reduce --values or --max-length to at most 10000 inputs"
  let answer ← discover live kind scope fuel timeout
  let context := live.summary.mergeObj (obj (kind.metadata ++ scope.fields ++ [("lock",js digest), ("originalTranslation",field lock "translation"),
    ("operatorChanges",.arr (changes source live.decl)), ("roles",toJson roles),
    ("transform",js kind.name), ("tested",field answer "tested"),
    ("excluded",field answer "excluded"), ("pairs",toJson total),
    ("fuel",toJson fuel)]))
  let result ← try
    if str answer "reason" != "candidate" then pure (inconclusive (str answer "reason"))
    else
      let some (w,origin) := scope.witness? kind answer
        | reject "rejected" "Unexpected observation or input outside search bounds"
      let (negative,proof) := w.sources kind spec digest fuel
      let certificate ← certify live negative proof dir timeout
      let row := w.json kind
      let key := if kind.isKeyed then s!" with key {w.key}" else ""
      let (location,detail) := match kind,w.prediction with
        | .update op, .cell j _ =>
          if decide (op.writes w.xs w.key j) then ("updated ", [("region",js "updated")])
          else ("preserved ", [("region",js "preserved")])
        | _, _ => ("",[])
      let msg := s!"On {w.xs}{key}, the model gave {w.observed} for {location}{w.label}. Expected {field row "expected"}."
      pure (certificate.mergeObj (status "counterexample" (origin ++ detail ++ [("witness",row),
        ("regression_cpp",js (w.regression kind roles)), ("message",js msg)])))
  catch e => unconfirmed e
  unless (← live.snapshot) == snap && live.sameConfig (← read live.configPath) &&
      (← Database.evidence live.entry) == field live.decl "build" do
    reject "stale" "Project or source changed during transform search"
  let report := context.mergeObj result
  if let some dst := opts.out then
    if str result "status" == "counterexample" then
      return report.setObjVal! "directory" (js (← publish dir dst))
  return report

end Theseus.Terminal.Transform
