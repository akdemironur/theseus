import tests.framework.AuditModules
import InspectChecks

open Lean Theseus Framework Framework.Buffer Mutable Discovery Tests InspectChecks

namespace InspectChecks

/-- error: expected a fresh, unqualified inspection name -/
#guard_msgs in
cpp_inspect_discovery Exact from Examples.program "_Z5weighPii"
  requires (fun _ _ => True)
  modifies allCells
  ensures (fun _ _ _ _ => True)
  on "step" from 0 take 1

example : Exact.selected = Range.selected := rfl

end InspectChecks

namespace InspectAudit

/-- error: expected a fresh, unqualified inspection name -/
#guard_msgs in
cpp_inspect_discovery InspectChecks.Exact from Examples.program "_Z5weighPii"
  requires (fun _ _ => True)
  modifies allCells
  ensures (fun _ _ _ _ => True)
  on "step" from 0 take 1

/-- error: C++ selection failed, no matching definition for missing -/
#guard_msgs in
cpp_inspect_discovery Missing from Examples.program "missing"
  requires (fun _ _ => True)
  modifies allCells
  ensures (fun _ _ _ _ => True)
  on "entry" from 0 take 1

/-- error: at most 32 rows at a time -/
#guard_msgs in
cpp_inspect_discovery TooMany from Examples.program "_Z6stridePii"
  requires (fun _ _ => True)
  modifies allCells
  ensures (fun _ _ _ _ => True)
  on "exit" from 0 take 33

/--
error: Type mismatch
  True
has type
  Prop
but is expected to have type
  List Int → Int → Nat → Prop
-/
#guard_msgs in
cpp_inspect_discovery BadFrame from Examples.program "_Z6stridePii"
  requires (fun _ _ => True)
  modifies True
  ensures (fun _ _ _ _ => True)
  on "step" from 0 take 1

set_option maxHeartbeats 15000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for mod in [`Exploration,`ExplainChecks,`Strength] do
    if env.header.moduleNames.contains mod then throwError "unexpected import {mod}"
  for ns in [`InspectAudit.Missing,`InspectAudit.TooMany,`InspectAudit.BadFrame] do
    if env.isNamespace ns then throwError "leaked namespace {ns}"
  for ns in [`InspectChecks.Exact,`InspectChecks.Range,`InspectChecks.Weight] do
    for n in [`selected,`allowed,`writes,`result] do
      unless env.contains (ns ++ n) do throwError "missing input {ns}.{n}"
    for n in [`correct,`inferred,`spec] do
      if env.contains (ns ++ n) then throwError "unexpected provider {ns}.{n}"
  for (proof,selected) in [(``wrongEnd,``Exact.selected),(``three,``Exact.selected),
       (``secondEdge,``Weight.selected)] do
    checkPass env [proof] [``suggest,``unprovedRows,``Failure.diagnose,``Runs.discover,``Mutable.implement]
      [``Examples.program,selected,``definition,``Explain.checked,``Explain.resolve,
       ``Flow.discover,``Failure.sound,``Failure.refute]
  checkPass env [``contrast] [``suggest,``unprovedRows,``Failure.diagnose,``Runs.discover,``Mutable.implement]
    [``Examples.program,``Exact.selected,``Exact.allowed,``Exact.result,``Range.result,
     ``Flow.discover,``Space.edges,``Space.images,``Failure.eval]
  logInfo "checked inspection inputs, rollback and independent refutations"

end InspectAudit
