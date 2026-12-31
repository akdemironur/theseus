import DiscoveryAudit
import ConjunctRead
import ConjunctList
import ConjunctWrite

/-! The declarations below check the entire original contracts. The providers
have no access to this module, the other provider or a previous proof. -/
namespace Mixed
open Lean Theseus Tests Framework Framework.Buffer Framework.Buffer.Mutable DiscoveryAudit
set_option maxRecDepth 8192

-- Multiple possible cursors must not consume the entire search budget.
private def crowded := [[["a"], ["b"], ["c"], ["d"]], [["e"]], [[]]]
example : Discovery.replayOrder crowded = [["a"], ["e"], [], ["b"]] := by decide +kernel
example : Discovery.replayOrder crowded ["h"] =
    [["h","a"], ["h","e"], ["h"], ["a"]] := by decide +kernel

private def three {p} (d : Definition p) : Scalar.Layout Int :=
  Scalar.layoutOf d fun a n k => [.ptr a, .int n, .int k]

example : Mutable.Contract Demo.program "_Z11count_equalPKiii" (three Length.selected)
    (fun xs _ => 0 < xs.length ∧ xs.length ≤ 2147483647) 5
    (fun xs k a v => outside (fun _ _ _ => False) xs k a ∧
      a = xs ∧ 0 < a.length ∧ v = .num (xs.count k)) := Length.correct

example : Mutable.Contract Demo.program "_Z11count_equalPKiii" (three Nonempty.selected)
    (fun xs _ => xs ≠ [] ∧ xs.length ≤ 2147483647) 5
    (fun xs k a v => outside (fun _ _ _ => False) xs k a ∧
      a = xs ∧ a ≠ [] ∧ v = .num (xs.count k)) := Nonempty.correct

example : Mutable.Contract Demo.Transfer.program "_Z10fill_countPiii" (three Fill.selected)
    (fun xs _ => 0 < xs.length ∧ xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ 0 < a.length ∧
      v = .num (min xs.length k.toNat) ∧ Each a (fun j x => x = j)) := Fill.correct

private def count (mod ns reduction : Name) : Provider :=
  ⟨ns, mod, `Program, ``Demo.program, "_Z11count_equalPKiii", 2, 5, 0,
   false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``List.count_append,
     ``Mutable.take_succ_cell], [``Read.localVar], [reduction]⟩

private def requests : List Provider := [
  count `ConjunctRead `Mixed.Length ``Length.reduction0,
  count `ConjunctList `Mixed.Nonempty ``Nonempty.reduction0,
  ⟨`Mixed.Fill, `ConjunctWrite, `TransferProgram, ``Demo.Transfer.program,
   "_Z10fill_countPiii", 2, 5, 1, false, true, "<",
   [``Runs.branch, ``Read.atIndex, ``Runs.increase], [``Read.localVar], [``Fill.point0, ``Fill.reduction0]⟩]

set_option maxHeartbeats 24000000 in
run_meta do
  let env ← getEnv
  let clients := [`ConjunctRead, `ConjunctList, `ConjunctWrite, `Program, `TransferProgram]
  checkScope env (clients ++ [`DiscoveryAudit, `Theseus.Framework.RegionDiscover, `Theseus.Framework.RegionTransfer,
    `Theseus.Framework.RegionProject, `Theseus.Framework.RegionNormalize, `Theseus.Framework.RegionOrigins, `Theseus.Framework.RegionSlices, `Theseus.Framework.RegionZones])
  let exclude := [`Theseus.Framework.Buffer.Discovery.Region, `Theseus.Framework.Buffer.Mutable.Flow,
    `Theseus.Framework.Buffer.Discovery.suggest, ``Runs.annotate, ``Runs.loop, ``Scalar.implement]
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

end Mixed
