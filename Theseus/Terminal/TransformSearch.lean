import Theseus.Terminal.Counterexample
import Theseus.Terminal.TransformRefutation

/-! Bounded search on the live mutable translation. Never load the working
    proof. Only a fresh library lock, audit and replay can confirm a witness. -/
namespace Theseus.Terminal.Transform
open Lean System Counterexample

private def probeSource := include_str "TransformProbe.lean.in"

private def discover (p : Project) (op : Query.CountWhere.Op) (opts : Counterexample.Options)
    (fuel timeout : Nat) : IO Json := IO.FS.withTempDir fun work => do
  let b : Build := {rt := p.rt, dir := p.dir, work, tools := "", cache := none, timeout}
  let (b,ok) ← b.compile "Imported" p.code
  unless ok do reject "lean_error" "Failed to compile Imported" [("diagnostics",field b.messages "Imported")]
  let probe := (probeSource.replace "@COMPARISON@" (comparison op)).replace "@COMPACT@" (toString (compacts op))
  save (work/"TransformProbe.lean") probe
  let r ← b.run b.rt.lean.toString #["--run","TransformProbe.lean",toString opts.maxLength,
    toString fuel,(toJson opts.values).compress]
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
  let total := (List.range (opts.maxLength+1)).foldl (fun n i => n + opts.values.length^(i+1)) 0
  if total > 10000 then reject "invalid_input" "Reduce --values or --max-length to at most 10000 input pairs"
  let snap ← p.snapshot
  let (lock,source,_,spec) ← Query.checkedInputs p.rt p.dir digest "Reviewed" (library := true)
  let (live,fn) ← p.reselect
  let settings := fun decl => without (field decl "build") ["dependencies","preprocessedHash"]
  unless field lock "selection" == field (field p.cfg "targets") p.target && settings source == settings live.decl do
    reject "stale" "Selected declaration or build settings changed since the transform was reviewed"
  let (op,roles) ← reviewed spec live.decl fn
  let answer ← discover live op opts fuel timeout
  let context := live.summary.mergeObj (obj [("lock",js digest), ("originalTranslation",field lock "translation"),
    ("operatorChanges",.arr (changes source live.decl)), ("roles",toJson roles),
    ("transform",js (name (.keyed op))), ("tested",field answer "tested"), ("pairs",toJson total),
    ("values",toJson opts.values), ("maxLength",toJson opts.maxLength), ("fuel",toJson fuel)])
  let result ← try
    if str answer "reason" != "candidate" then pure (inconclusive (str answer "reason"))
    else
      let some w := Witness.read? (field answer "witness") op opts.maxLength opts.values
        | reject "rejected" "Unexpected observation or input outside search bounds"
      let (negative,proof) := w.sources op spec digest fuel
      let certificate ← certify live negative proof dir timeout
      let row := w.json op
      let label := if let some j := w.index then s!"cell {j}" else "return"
      let msg := s!"On {w.xs} with key {w.key}, the model produced {w.observed} at {label}. Expected {field row "expected"}."
      pure (certificate.mergeObj (status "counterexample" [("witness",row),
        ("regression_cpp",js (w.regression op roles)), ("message",js msg)]))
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
