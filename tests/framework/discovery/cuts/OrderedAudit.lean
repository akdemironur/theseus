import Threshold
import CutReturn
import RegionCut
import DiscoveryAudit

/-! Check the expected signature, permission, domain and return independently
    of the generated roles and of the projection used for search. -/
namespace OrderedAudit
open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable Theseus.Tests

set_option maxRecDepth 8192

example : Scalar.Contract (α := Fin 2 → Int) Shift.program "_Z9thresholdiPKiii"
    (Scalar.layoutOf Args.Threshold.selected fun a n x => [.int (x 0),.ptr a,.int n,.int (x 1)])
    (fun xs x => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·) ∧
      -2147483648 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2147483647)
    (fun _ => 7) (fun xs x => xs.findIdx (fun y => decide (x 0 + x 1 ≤ y))) :=
  Args.Threshold.correct

private def order {p} (d : Definition p) : Scalar.Layout Int :=
  Scalar.layoutOf d fun a n k => [.ptr a, .int n, .int k]

example : Mutable.Contract Demo.program "_Z11lower_boundPKiii" (order ReturnOnRight.selected)
    (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)) 6
    (fun xs k a v => outside (fun _ _ _ => False) xs k a ∧
      a = xs ∧ .num (xs.findIdx (fun x => decide (k ≤ x))) = v) :=
  ReturnOnRight.correct

example : Mutable.Contract Demo.program "_Z11lower_boundPKiii" (order DifferentCuts.selected)
    (fun xs k => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·) ∧
      xs.findIdx (fun x => decide (k < x)) = xs.length) 6
    (fun xs k a v => outside (fun _ _ _ => False) xs k a ∧
      a = xs ∧ v = .num (xs.findIdx (fun x => decide (k ≤ x)))) :=
  DifferentCuts.correct

set_option maxHeartbeats 18000000 in
run_meta do
  let env ← getEnv
  let apps := [`Threshold,`CutReturn,`RegionCut]
  checkScope env (apps ++ [`Program,`ShiftProgram,`DiscoveryAudit,`StrongLoop,`StrongCall,
    `StrongSteps,`StrongRender,`StrongDiscover,`Theseus.Framework.RegionOrigins,`Theseus.Framework.RegionZones,`Theseus.Framework.RegionTransfer,
    `Theseus.Framework.RegionProject,`Theseus.Framework.RegionSlices,`Theseus.Framework.RegionNormalize,`Theseus.Framework.RegionDiscover])
  for m in env.header.moduleNames do
    if [`Theseus.Framework.ScalarInfer,`Theseus.Framework.ScalarFlow].contains m then
      throwError "unexpected template engine {m}"
  let blocked := [`Theseus.Library,`Theseus.Applications,`Theseus.run,`Theseus.outcomes,
    ``Discovery.suggest,``Discovery.readQuery,``Discovery.cut?,``Discovery.declareCut,
    ``Runs.write,``Logic.Indexed.slice.update]
  checkParts env apps blocked []
  let common := [``Discovery.cutAlign,``Discovery.natRank,``Discovery.diffQuotient,
    ``Scalar.partitionAt,``List.findIdx_le_length]
  checkPass env [``Args.Threshold.correct] ([`ReturnOnRight,`DifferentCuts,``Runs,
    ``Mutable.Contract,``Scalar.implement,``Scalar.Run.loop] ++ blocked) (common ++
    [``Shift.program,``Args.Threshold.observation,``Args.Threshold.binding,``Args.Threshold.inferred,
     ``Scalar.implementChecked,``Scalar.Pack.params,``Scalar.bindAll,``Scalar.Run.discover,
     ``Scalar.Run.branch,``Scalar.Reads.atIndex,``Scalar.Run.localWrite,``Scalar.Run.returnChecked,
     ``Scalar.Body.finish])
  for (ns,mod,peer) in [(`ReturnOnRight,`CutReturn,`DifferentCuts),
      (`DifferentCuts,`RegionCut,`ReturnOnRight)] do
    DiscoveryAudit.checkProvider env ⟨ns,mod,`Program,``Demo.program,"_Z11lower_boundPKiii",
      3,6,0,false,true,"<",[``Runs.branch,``Read.atIndex,``Runs.localWrite,``Discovery.diffQuotient,
      ``Discovery.cutAlign],[``Read.localVar],[ns ++ `observation,``Scalar.partitionAt,``List.findIdx_le_length]⟩
    checkPass env [ns ++ `correct] (peer :: `Args.Threshold :: blocked) common
  logInfo "checked three independent ordered observations"

end OrderedAudit
