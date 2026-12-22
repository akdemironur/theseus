import Theseus.Terminal.Feedback

/-! Optional contract assessment. The current locked theorem and every
    project declaration still pass the full audit and independent replay. -/
namespace Theseus.Terminal.Audit
open Lean

private def source := include_str "Assessment.lean.in"

def run (p : Project) (timeout : Nat) : IO Json := do
  let checked ← p.check "verify" true timeout (some ("TerminalAssessment", source))
  if str checked "status" != "verified" then return checked
  let reports := (rows checked "extra_diagnostics").filterMap fun msg => do
    let report ← (Json.parse (str msg "data")).toOption
    guard (str report "format" == "theseus.assessment/v1")
    return report
  let #[report] := reports | reject "rejected" "Missing or ambiguous contract assessment"
  let result := status "audited" [
    ("assessment", report), ("lock", field checked "lock"),
    ("theorem", field checked "theorem"), ("replayed", field checked "replayed"),
    ("kernel_ms", field checked "kernel_ms"),
    ("message", js ("Domain evidence is " ++ str (field report "domain") "status" ++
       ". See --json for the exact scope, assumptions and dependencies."))]
  return result.mergeObj p.summary

end Theseus.Terminal.Audit
