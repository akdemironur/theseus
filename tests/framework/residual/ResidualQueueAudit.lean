import ResidualQueue
import Theseus.Library.Queue.Links
import tests.framework.AuditParts

namespace ResidualCases.QueueRefusal
open Theseus Library Library.Queue Library.Circular Logic Logic.Indexed
open Framework Framework.Residual

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem tableSlice : (queueSites.drop 4).take 2 = compactSites ∧
    (queueRows.drop 4).take 2 = compactRows := ⟨rfl,rfl⟩

theorem compactClients : RefusalAt clientA ∧ RefusalAt clientB :=
  ⟨compact linkA, compact linkB⟩

theorem clients : RefusalAt clientA ∧ RefusalAt clientB :=
  ⟨specialized linkA, specialized linkB⟩

/-- Keep both rows consistent with one another, but replace false by true. -/
def changedRows : List Row :=
  let ret := Source.retBool "21:28" 1
  let test := Row.test Source.empty [.exec (.block [ret])] [.exec .skip]
  (queueRows.set 4 test).set 5 (.enter [.exec ret])

private def returnsZero : Option (List State) → Bool
  | some [.live (.eval _ :: .choose _ [.exec (.block [.ret (some (.lit _ n))])] _ :: _) _ _] => n == 0
  | some [.live (.exec (.ret (some (.lit _ n))) :: _) _ _] => n == 0
  | _ => false

theorem changed {p : Program} (link : Header.Linked library p) (k : Code) (vs : Stack) (m : Memory) :
    interpret p queueSites 4 k vs m ≠ resumeAt changedRows 4 k vs m ∧
    interpret p queueSites 5 k vs m ≠ resumeAt changedRows 5 k vs m := by
  rw [sound (linkedRows link queueBuilt),sound (linkedRows link queueBuilt)]
  constructor <;> intro eq <;>
    exact Bool.noConfusion (show true = false from congrArg returnsZero eq)

theorem rejected {p : Program} (link : Header.Linked library p) :
    queueRows.length = changedRows.length ∧ specialize p queueSites ≠ some changedRows :=
  ⟨rfl,fun eq => (changed link [] [] {}).1 (sound eq 4 _ _ _)⟩

variable {m out : Memory} {s : Queue.Site} {q : Buffer Int}
  {a : Addr} {c : Block} {j : Nat} {y : Int}

theorem unpaid (same : out.blocks.size = m.blocks.size) : ¬ Keeps m out s q a c j y := by
  intro h
  have := h.size
  omega

/-- Paying for a new block while leaving the receiver live also fails. -/
theorem stillLive (b : Block) (live : out.blocks[m.blocks.size]? = some (some b)) :
    ¬ Keeps m out s q a c j y := by
  intro h
  cases live.symm.trans h.hole

/-- Even a new live integer at the same address must retain both
    the output generation and the original value. -/
theorem overwritten {c' : Block} {j' : Nat} {y' : Int}
    (cell : Slot out a c' j' .int .live (.num y')) (bad : j' ≠ j ∨ y' ≠ y) :
    ¬ Keeps m out s q a c j y := by
  intro h
  have eq := Option.some.inj (Option.some.inj (cell.present.symm.trans h.output.present))
  subst c'
  have g := cell.gen.symm.trans h.output.gen
  have v := Value.num.inj (cell.stored.symm.trans h.output.stored)
  exact bad.elim (· g) (· v)

#print axioms overwritten
#print axioms linkedStatement
#print axioms linkedRows
#print axioms QueueRefusal.direct
#print axioms normalized
#print axioms specialized
#print axioms reference
#print axioms compact
#print axioms compactClients
#print axioms tableSlice
#print axioms clients
#print axioms changed
#print axioms rejected
#print axioms unpaid
#print axioms stillLive

open Lean Theseus.Tests
set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let roots := [``QueueRefusal.direct,``normalized,``specialized,``compact,``reference]
  for root in roots do
    let some (.thmInfo th) := env.checked.get.find? root | throwError "missing {root}"
    unless th.type.equal (mkConst ``Refusal) do throwError "changed refusal statement for {root}"
  let blocked := [`Theseus.run,`Theseus.initial_sound,`Theseus.Applications,`Lean.ofReduceBool,
    `Lean.ofReduceNat,`Lean.trustCompiler,``Normalize.prepare,``interpret]
  let live := [``beginPop,``evaluates,``finishPop,``kept,``Method.enter,``Method.leave,
    ``Source.pop_def,``Inside.empty,``Arguments.jumpScope,``Slot.transport,``To.choose,
    ``To.wp,``retired_size]
  let useTable := [``linkedRows,``linkedStatement,``Occurrence.At.link,
    ``applyGuard,``applyRow,``Residual.transition,``unfoldRow]
  let full := [``queueBuilt,``queueRows,``specialized]
  let small := [``compactBuilt,``compactRows,``compact]
  let table := useTable ++ full ++ small
  let base := blocked ++ [``pop_empty,``reference]
  checkPass env [``QueueRefusal.direct] (base ++ table ++ [``normalized]) live
  checkPass env [``normalized] (base ++ table ++ [``QueueRefusal.direct]) live
  let plain := [``QueueRefusal.direct,``normalized]
  checkPass env [``specialized] (base ++ plain ++ small) (live ++ useTable ++ full)
  checkPass env [``compact] (base ++ plain ++ full) (live ++ useTable ++ small)
  checkPass env [``compactClients] (base ++ plain ++ full) [``compact,``linkA,``linkB]
  checkPass env [``reference] (blocked ++ table ++ plain)
    [``pop_empty,``kept]
  checkPass env [``clients] (base ++ plain ++ small) [``specialized,``linkA,``linkB]
  checkParts env [`Theseus.Framework.ResidualLink,`ResidualQueue] blocked roots

end ResidualCases.QueueRefusal
