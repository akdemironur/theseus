import DiscoveryAudit
import EmptyReview
import WitnessNull

/-! Restate both contracts and inspect the actual providers. No provider
imports the other, the empty-input extension or this audit. -/
namespace Witnessed
open Lean Theseus Tests Framework Framework.Buffer Framework.Buffer.Mutable DiscoveryAudit
set_option maxRecDepth 8192

example : Mutable.Contract Examples.program "_Z5weighPii"
    (Scalar.layoutOf Weight.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 1073741823) 4
    (fun xs k a v => outside (fun _ _ _ => False) xs k a ∧ a = xs ∧
      ∃ t : Nat, v = .num t ∧ xs.length ≤ t ∧ t ≤ 2 * xs.length ∧
        t = xs.length + xs.countP (fun x => decide (x < 0))) := Weight.correct

example : Mutable.Contract Demo.Transfer.program "_Z10fill_countPiii"
    (Scalar.layoutOf Fill.selected fun a n k => [.ptr a, .int n, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ Each a (fun j x => x = j) ∧
      ∃ t : Nat, Value.num t = v ∧ t ≤ xs.length ∧ min xs.length k.toNat = t) := Fill.correct

example (xs : List Int) (k : Int) :
    Weight.reduction0 xs k = ↑(xs.length + xs.countP (fun x => decide (x < 0))) := rfl
example (xs : List Int) (k : Int) :
    Fill.reduction0 xs k = ↑(min xs.length k.toNat) := rfl

private def requests : List Provider := [
  ⟨`Witnessed.Weight, `WeightResult, `Development, ``Examples.program, "_Z5weighPii", 2, 4, 0,
   false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.localWrite, ``Runs.increase,
    ``List.countP_append, ``Mutable.take_succ_cell], [``Read.localVar], [``Weight.reduction0]⟩,
  ⟨`Witnessed.Fill, `FillResult, `TransferProgram, ``Demo.Transfer.program, "_Z10fill_countPiii",
   2, 5, 1, false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.increase],
   [``Read.localVar], [``Fill.point0, ``Fill.reduction0]⟩]

set_option maxHeartbeats 24000000 in
run_meta do
  let env ← getEnv
  let clients := [`WeightResult, `FillResult, `Development, `TransferProgram, `WitnessNull]
  checkScope env (clients ++ [`DiscoveryAudit, `EmptyReview, `Theseus.Framework.RegionDiscover, `Theseus.Framework.RegionTransfer,
    `Theseus.Framework.RegionProject, `Theseus.Framework.RegionNormalize, `Theseus.Framework.RegionOrigins, `Theseus.Framework.RegionSlices, `Theseus.Framework.RegionZones])
  let exclude := [`Theseus.Framework.Buffer.Discovery.Region, `Theseus.Framework.Buffer.Mutable.Flow,
    ``Discovery.withResultWitness, ``Discovery.extractReduction, ``Discovery.readQuery,
    ``Discovery.suggest, ``Runs.annotate, ``Runs.loop, ``Scalar.implement]
  checkParts env clients exclude []
  for r in requests do
    let some i := env.header.moduleNames.idxOf? r.provider | throwError "missing provider"
    let info := env.header.moduleData[i]!
    let engine := if r.writes == 0 then `Theseus.Framework.Discover else `Theseus.Framework.RegionDiscover
    unless (info.imports.map (·.module)).toList.filter (· != `Init) == [engine, r.source] do
      throwError "unexpected imports for {r.ns}"
    for d in info.constants do
      if let some v := d.value? (allowOpaque := true) then
        if v.getUsedConstants.contains ``Runs.write then throwError "unmediated store in {d.name}"
    checkProvider env r
    let root := r.ns ++ `correct
    checkPass env [root] (exclude ++ ((requests.map (·.ns ++ `correct)).erase root)) [root]
    checkPass env [r.ns ++ `inferred] exclude [r.ns ++ `reduction0, ``List.take]
  EmptyAudit.checkedExtension env ``Nullable.weight `Witnessed.Weight
  EmptyAudit.checkedExtension env ``Nullable.fill `Witnessed.Fill
  logInfo "checked both exact observations, allocated calls and null extensions"

end Witnessed
