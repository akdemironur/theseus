import InteractionLoopCharges
import Theseus.Library.Mini.Links
import tests.framework.AuditParts

namespace GrowthReplay.InteractionLoop
open Theseus Library Library.Mini Mini.Grow Logic Logic.Indexed
open Applications.Rebuild

/-- A derived price observation, supplementary to the full CopyPrefix
    judgment. The thirteen entry slots precede the loop. On a nonempty
    input even a refusal before the first completed copy incurs work. -/
def Debit (p : Program) : Prop :=
  ∀ {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {n : Nat} {last : Addr}
    {i : Info} {order : List Nat} {stack vs : Stack} {k : Code},
    Ready m s q → PlanAt m q.plan b → b.Legal → b.allocations ≠ 0 →
    0 < n → n ≤ limit → q.size ≤ n →
    gather order stack = ([.ptr s.loc,.num n,.ptr last],vs) →
    Object.Ordinary k → (∀ j, escapesCleanup (Catch.object j) k = false) →
    m.blocks.size+7*q.size+14 ≤ 2^31 →
    ∃ next out, To p (.live (.invoke i growName order :: k) stack m) (.live next vs out) ∧
      (next = tail k ∨ ∃ j, next = .propagate (Catch.object j) :: Scan.again :: tail k ∧
        out.blocks.size = j+1) ∧
      out.blocks.size = m.blocks.size+13+fee q.items (b.spend .allocation) ∧
      (0 < q.size → out.blocks.size ≠ m.blocks.size+13)

theorem debit {p : Program} (arm : CopyPrefix p) : Debit p := by
  intro m s q b n last i order stack vs k old budget legal ok pos le space hd ordinary safe room
  let g := temp m s q n last
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have sz : g.f.bs.size = m.blocks.size+3 := temp_size
  have pre : (prepared g b).blocks.size = m.blocks.size+13 := by
    rw [prepare_size hp,sz]
  have nonzero (positive : 0 < q.size) : 3 ≤ fee q.items (b.spend .allocation) := by
    unfold Mini.State.size at positive
    cases eq : q.items with
    | nil => rw [eq] at positive; cases positive
    | cons => exact noUnpaid _ _ _
  have unpaid (y : Nat) (amount : y = m.blocks.size+13+fee q.items (b.spend .allocation))
      (positive : 0 < q.size) : y ≠ m.blocks.size+13 := by
    have := nonzero positive
    omega
  have run := arm (i:=i) old budget legal ok pos le space hd ordinary safe room
  obtain ⟨out,v,a,c,_,result⟩ := checked (seed old budget legal pos le space last) run
  rcases result with ⟨_,_,path,paid,_⟩ | ⟨_,_,_,_,_,_,path,paid,_⟩
  · rw [pre] at paid
    exact ⟨_,_,path,.inl rfl,paid,unpaid _ paid⟩
  · rw [pre] at paid
    exact ⟨_,_,path,.inr ⟨_,rfl,by simp [Dynamic.install]⟩,paid,unpaid _ paid⟩

theorem explicitDebit : Debit Mini.program := debit (explicit linked)
theorem inferredDebit : Debit Mini.program := debit (inferred linked)

#print axioms debit
#print axioms explicitDebit
#print axioms inferredDebit

open Lean Tests
set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [`Theseus.Applications.Rebuild.fail, `Theseus.Applications.Rebuild.fill,
    `Theseus.Applications.Rebuild.unwind, `Theseus.Applications.Rebuild.Scan.Frame.dropTemp,
    `GrowthReplay.execute, `GrowthReplay.retire, `GrowthReplay.witness, ``initial_sound]
  let manual := [``copy_prefix, ``Scan.loop, ``Framework.While.prove]
  let derived := [``inferredLoop, ``traverse, ``resume, ``reserve]
  let common := [``enter, ``prepare, ``seed, ``Scan.Frame.test, ``Scan.step, ``Scan.stop,
    ``Scan.Run.cons, ``Scan.Progress.prepend, ``Append.success, ``Append.denied, ``Append.failed]
  let price := [``advance, ``debit, ``checked, ``fullFee, ``shortFee, ``noUnpaid, ``exchange,
    ``heap.exchange, ``resources.covers, ``planBatch.covers, ``Catch.issue, ``linked]
  checkPass env [``explicit] (derived ++ blocked ++ [``advance, ``fee, ``Framework.SeparateLoop.budget])
    (common ++ manual)
  checkPass env [``inferred] (manual ++ blocked)
    (common ++ derived ++ [``advance, ``fee, ``Framework.SeparateLoop.budget])
  checkPass env [``explicitDebit] (derived ++ blocked) (price ++ manual)
  checkPass env [``inferredDebit] (manual ++ blocked) (price ++ derived)
  checkParts env [`InteractionLoop,`InteractionLoopCharges] blocked
    [``explicit,``inferred,``checked,``noUnpaid]

end GrowthReplay.InteractionLoop
