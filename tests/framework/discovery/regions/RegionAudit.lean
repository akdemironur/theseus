import DiscoveryAudit
import EmptyReview
import RegionEmpty

/-! Compare the same specifications as the explicit invariant providers.
    Check role boundaries, slot counts and the live loop, all checked
    stores, the signed return and the independent empty execution. -/
namespace RegionAudit
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Demo.Transfer.Infer
set_option maxRecDepth 8192

example : Mutable.Contract Demo.Flag.program "_Z10dutch_flagPii"
    (Scalar.layoutOf Demo.Infer.Flag.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun v => 0 ≤ v ∧ v ≤ 2)) 6
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·)) :=
  Demo.Infer.Flag.correct

example : Mutable.Contract Demo.Transfer.program "_Z7reversePii"
    (Scalar.layoutOf Reverse.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ a = xs.reverse) :=
  Reverse.correct

example : Mutable.Contract Demo.Transfer.program "_Z9partitionPiii"
    (Scalar.layoutOf Partition.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) 6
    (fun xs k a v => outside allCells xs k a ∧ ∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧
      a.Perm xs ∧ Each a (fun j x => (j < r → x < k) ∧ (r ≤ j → k ≤ x))) :=
  Partition.correct

example : Mutable.Contract Demo.Transfer.program "_Z9remove_ifPiii"
    (Scalar.layoutOf Remove.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ ∃ w : Nat, v = .num w ∧ w ≤ xs.length ∧
      a.take w = xs.filter (fun x => decide (x ≠ k)) ∧ Each a (fun j x => w ≤ j → x = cell xs j)) :=
  Remove.correct

example : Mutable.Contract Demo.Transfer.program "_Z10fill_countPiii"
    (Scalar.layoutOf Fill.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ v = .num (min xs.length k.toNat) ∧
      Each a (fun j x => x = j)) :=
  Fill.correct

example : Mutable.Contract Demo.Frame.program "_Z5stampiPii"
    (Scalar.layoutOf Demo.Infer.Frame.selected fun a n x => [.int x, .ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside (fun _ limit j => (j : Int) < limit) xs k a ∧
      v = .unit ∧ Each a (fun j x => (j : Int) < k → x = j)) :=
  Demo.Infer.Frame.correct

example : Mutable.Contract Demo.Variation.program "_Z10group_highiPii"
    (Scalar.layoutOf Demo.Variation.selected fun a n k => [.int k, .ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 6
    (fun xs k a v => outside allCells xs k a ∧ ∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧
      a.Perm xs ∧ Each a (fun j x => (j < r → x ≤ k) ∧ (r ≤ j → k < x))) :=
  Demo.Variation.correct

open Lean Theseus.Tests DiscoveryAudit

private def claims : List Provider := [
  ⟨`Demo.Infer.Flag, `RegionFlag, `FlagProgram, ``Demo.Flag.program, "_Z10dutch_flagPii",
   4, 6, 4, false, false, "<", [``Runs.localWrite, ``Read.atIndex, ``Runs.branch, ``Runs.decrease,
     ``Runs.increase, ``exchange], [``pairwise], [``perm_exchange]⟩,
  ⟨`Demo.Transfer.Infer.Reverse, `RegionReverse, `TransferProgram, ``Demo.Transfer.program, "_Z7reversePii",
   3, 5, 2, false, false, "<", [``Runs.localWrite, ``Read.atIndex, ``Runs.increase, ``Runs.decrease],
   [``cell_ext, ``cell_reverse], [``Reverse.point0]⟩,
  ⟨`Demo.Transfer.Infer.Partition, `RegionPartition, `TransferProgram, ``Demo.Transfer.program,
   "_Z9partitionPiii", 3, 6, 2, false, true, "<",
   [``Runs.localWrite, ``Read.atIndex, ``Runs.branch, ``Runs.increase, ``exchange],
   [``Read.localVar], [``perm_exchange]⟩,
  ⟨`Demo.Transfer.Infer.Remove, `RegionRemove, `TransferProgram, ``Demo.Transfer.program,
   "_Z9remove_ifPiii", 2, 5, 1, false, true, "<",
   [``Read.atIndex, ``Runs.branch, ``Runs.increase, ``filter_take_succ, ``take_set_append],
   [``Read.localVar], [``Remove.relation0, ``Remove.atResult0]⟩,
  ⟨`Demo.Transfer.Infer.Fill, `RegionFill, `TransferProgram, ``Demo.Transfer.program,
   "_Z10fill_countPiii", 2, 5, 1, false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.increase],
   [``Read.localVar], [``Fill.point0, ``Fill.reduction0]⟩,
  ⟨`Demo.Infer.Frame, `RegionFrame, `FrameProgram, ``Demo.Frame.program, "_Z5stampiPii",
   1, 4, 1, false, false, "<", [``Runs.branch, ``Runs.increase], [], [``Demo.Infer.Frame.point0]⟩,
  ⟨`Demo.Variation, `RegionVariation, `Variation, ``Demo.Variation.program, "_Z10group_highiPii",
   3, 6, 2, false, true, "<", [``Runs.localWrite, ``Read.atIndex, ``Runs.branch, ``Runs.decrease,
     ``exchange], [``Read.localVar], [``perm_exchange]⟩]

set_option maxHeartbeats 30000000 in
run_meta do
  let env ← getEnv
  let modules := [`DiscoveryAudit, `EmptyReview, `RegionEmpty, `RegionNullable,
    `Theseus.Framework.RegionDiscover, `Theseus.Framework.RegionTransfer, `Theseus.Framework.RegionProject, `Theseus.Framework.RegionNormalize, `Theseus.Framework.RegionOrigins,
    `Theseus.Framework.RegionSlices, `Theseus.Framework.RegionZones]
  let apps := claims.map Provider.provider
  let sources := (claims.map Provider.source).eraseDups
  checkScope env (modules ++ apps ++ sources)
  let excluded := [`Theseus.Framework.Buffer.Discovery.Region, `Theseus.Framework.Buffer.Mutable.Flow,
    `Theseus.Framework.Buffer.Discovery.suggest, ``Runs.annotate, ``Runs.loop, ``Scalar.implement]
  checkParts env (apps ++ sources ++ [`RegionEmpty]) excluded []
  for r in claims do
    let some idx := env.header.moduleNames.idxOf? r.provider | throwError "missing {r.provider}"
    let m := env.header.moduleData[idx]!
    unless (m.imports.map (·.module)).toList.filter (· != `Init) == [`Theseus.Framework.RegionDiscover,r.source] do
      throwError "unexpected imports for {r.ns}"
    for c in m.constants do
      if let some v := c.value? (allowOpaque := true) then
        if v.getUsedConstants.contains ``Runs.write then throwError "unmediated store in {c.name}"
    checkProvider env r
    let stem := r.ns.getString!
    let empty := `RegionEmpty ++ Name.mkSimple ("for" ++ stem)
    let root := r.ns ++ `correct
    let peers := (claims.map (·.ns ++ `correct)).erase root
    checkPass env [root,empty] (excluded ++ peers) [root,``Scalar.Run.stopped]
    EmptyAudit.checkedExtension env empty r.ns
    logInfo m!"{empty} checked both paths"

end RegionAudit
