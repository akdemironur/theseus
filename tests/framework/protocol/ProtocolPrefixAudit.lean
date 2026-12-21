import ProtocolPrefixCompare
import ProtocolEqualLink
import tests.framework.AuditParts

/-! Separate links and proof accounting. ProtocolPrefixCompare imports
    neither the method implementations nor the scheduler witnesses. -/
namespace ProtocolCheck.Prefix
open Theseus Framework Library Library.Concurrent

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {Q : Log O A → Int → Prop} {h tail : Log O A} {n : Int}

def Linked (p : Program) (c : Source O A) (d : Model O A X)
    (Q : Log O A → Int → Prop) (h tail : Log O A) (n : Int) :=
  ∃ es, Path p c (.boot (initial p)) (.finish (h ++ tail) es (.final (.normal n))) ∧
    Safe p c d Q (.finish (h ++ tail) es (.final (.normal n))) ∧ ¬Race.DataRace es ∧
    ∃ ws x, Trace c d ws (h ++ tail) x ∧ (∀ t, (ws t).complete) ∧ Report c d ws h tail x

theorem link (good : Verified p c d r Q) (check : Check c d h tail)
    (reach : ∃ es, Path p c (.boot (initial p)) (.finish (h ++ tail) es (.final (.normal n)))) :
    Linked p c d Q h tail n := by
  obtain ⟨es,path⟩ := reach
  exact ⟨es,path,client good check path⟩

/-- The same two machine witnesses supply the exact event lists for both arms. -/
abbrev CellGoal := Linked Cell.program Cell.config (Cell.model 0)
  (Applications.Protected.post 0) cellHead cellTail 2
abbrev FifoGoal := Linked program FIFO.parallel (FIFO.model 1) (FIFO.Result 1) fifoHead fifoTail 1

theorem cellExplicit : CellGoal :=
  link Applications.Protected.verified Explicit.cell (Applications.Protected.Witness.reaches false)
theorem cellInferred : CellGoal :=
  link Applications.Protected.verified Inferred.cell (Applications.Protected.Witness.reaches false)
theorem fifoExplicit : FifoGoal :=
  link Applications.Bounded.verified Explicit.fifo FIFO.Witness.one
theorem fifoInferred : FifoGoal :=
  link Applications.Bounded.verified Inferred.fifo FIFO.Witness.one

open FIFO

/-- The failure was published at the selected cut, and the response only
    closes it. The earlier successful pop wrote to the other output. -/
theorem failedAtCut (verified : FifoGoal) :
    let mid := Protocol.replay parallel (model 1) fifoHead
    let final := Protocol.replay parallel (model 1) (fifoHead ++ fifoTail)
    let price := Protocol.bill parallel (model 1) QueueCheck.rate
    mid.index true 0 = some (.saved .pop 123 (.popped false 123) 123 false) ∧
    (mid.workers true).last = 123 ∧ (mid.workers false).last = 10 ∧
    final.index true 0 = some (.saved .pop 123 (.popped false 123) 123 true) ∧
    price (fifoHead.take 7) = 3 ∧ price fifoHead = 4 ∧
    price (fifoHead ++ fifoTail.take 1) = 4 ∧ price (fifoHead ++ fifoTail) = 6 := by
  obtain ⟨_,path,_,_,_,_,_,_,report⟩ := verified
  dsimp only
  have saved := (report.preserved true 0)
  have prior : (Protocol.replay parallel (model 1) fifoHead).index true 0 =
      some (.saved .pop 123 (.popped false 123) 123 false) := rfl
  rw [prior] at saved
  obtain ⟨done,record,_⟩ := saved.saved
  have closed : done = true := by cases done <;> first | rfl | cases record
  exact ⟨prior,rfl,rfl,closed ▸ record,rfl,rfl,rfl,(Paths.queue path).1⟩

theorem rejectWrongCell :
    (Protocol.replay parallel (model 1) fifoHead).index true 0 ≠
      some (.saved .pop 123 (.popped false 123) 10 false) := by
  intro bad
  cases bad

theorem rejectLostCommit :
    ¬Protocol.Extension (model 1) (Protocol.replay parallel (model 1) (fifoHead.take 7))
      fifoTail (Protocol.replay parallel (model 1) (fifoHead ++ fifoTail)) := by
  intro wrong
  have count := congrArg List.length wrong.exact.2
  cases count

#print axioms cellExplicit
#print axioms cellInferred
#print axioms fifoExplicit
#print axioms fifoInferred
#print axioms failedAtCut
#print axioms rejectWrongCell
#print axioms rejectLostCommit

namespace Audit
open Lean Theseus.Tests

/-- Count expanded expression occurrences using cached subtotals for shared nodes. -/
private def size (e : Lean.Expr) : StateM (Std.HashMap Lean.Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => do return 1 + (← size f) + (← size a)
    | .lam _ t b _ | .forallE _ t b _ => do return 1 + (← size t) + (← size b)
    | .letE _ t v b _ => do return 1 + (← size t) + (← size v) + (← size b)
    | .mdata _ t | .proj _ _ t => do return 1 + (← size t)
    | _ => pure 1
  modify (·.insert e n)
  return n

/-- Charge each reachable declaration body once per selection. Stop
    at the common launch contract. Include the shared comparison goal,
    replay definitions and proof helpers in both arms. -/
private def measure (env : Environment) (roots : List Name) : CoreM Unit := do
  let scope := [`ProtocolPrefixCompare,`Theseus.Framework.ProtocolReplay,
    `Theseus.Framework.ProtocolIdentity]
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut declarations : Nat := 0
  let mut expanded : Nat := 0
  let mut entry : Nat := 0
  while let name :: more := todo do
    todo := more
    if seen.contains name then continue
    seen := seen.insert name
    let some owner := env.getModuleIdxFor? name | throwError "unresolved {name}"
    unless scope.contains env.header.moduleNames[owner.toNat]! do continue
    let some info := env.checked.get.find? name | throwError "missing {name}"
    todo := info.type.getUsedConstants.toList ++ todo
    let some value := info.value? (allowOpaque:=true) | continue
    let count := ((size value).run {}).1
    if roots.contains name then entry := entry + count
    declarations := declarations + 1
    expanded := expanded + count
    todo := value.getUsedConstants.toList ++ todo
  logInfo m!"{roots} root bodies={entry} scoped values={declarations} expanded={expanded}"

set_option maxHeartbeats 14000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let calculated := [``Protocol.prefixLaw,``Protocol.records,``Protocol.agree,
    ``Protocol.derive,``Protocol.track,``Protocol.Extension.grows,``Protocol.Correct.step]
  let againstExplicit := `ProtocolCheck.Prefix.Inferred :: calculated
  let againstInferred := [`ProtocolCheck.Prefix.Explicit]
  let cellProof := [``Explicit.cellBefore,``Explicit.cellAfter,``Explicit.cellCut,``Explicit.cellEnd]
  let fifoProof := [``Explicit.fifoBefore,``Explicit.fifoAfter,``Explicit.fifoCut,``Explicit.fifoEnd]
  let manual := [``Explicit.assemble,``Explicit.align,``Trace.rec,``Steps.extension,
    ``Explicit.table,``Protocol.Extension.append,``Protocol.Grows.close]
  let inferred := [``Inferred.check,``Inferred.steps,``Protocol.Extension.split] ++ calculated
  let witnesses := [``Applications.Protected.Witness.reaches,``FIFO.Witness.one,``FIFO.Witness.zero,
    ``FIFO.Witness.delayed,``Applications.Protected.verified,``Applications.Bounded.verified,
    ``Applications.Protected.implementation,``Applications.Bounded.certified]
  let banned := [`ProtocolCheck.Equal,`ProtocolCheck.Reached,`ProtocolCheck.Examples,
    ``Protocol.issue,``Protocol.Counters.infer,``Protocol.Plan.all]
  let openBlocks := witnesses ++ banned
  checkPass env [``client] (openBlocks ++ againstExplicit ++ againstInferred)
    [``Verified.adequacy,``Path.raceFree]
  checkPass env [``Explicit.cell] (openBlocks ++ againstExplicit ++ fifoProof)
    (``Protocol.Grows.publish :: manual ++ cellProof)
  checkPass env [``Explicit.fifo] (openBlocks ++ againstExplicit ++ cellProof)
    (``Protocol.Grows.new :: manual ++ fifoProof)
  for root in [``Inferred.cell,``Inferred.fifo] do
    checkPass env [root] (openBlocks ++ againstInferred) inferred
  let linked := [``link,``client,``Verified.adequacy]
  let cell := [``Applications.Protected.Witness.reaches,``Applications.Protected.verified] ++ linked
  let fifo := [``FIFO.Witness.one,``Applications.Bounded.verified] ++ linked
  let other := [``FIFO.Witness.zero,``FIFO.Witness.delayed] ++ banned
  checkPass env [``cellExplicit] (other ++ againstExplicit ++ [``FIFO.Witness.one])
    (``Explicit.cell :: cell ++ manual)
  checkPass env [``cellInferred] (other ++ againstInferred ++ [``FIFO.Witness.one])
    (``Inferred.cell :: cell ++ inferred)
  checkPass env [``fifoExplicit] (other ++ againstExplicit ++ [``Applications.Protected.Witness.reaches])
    (``Explicit.fifo :: fifo ++ manual)
  checkPass env [``fifoInferred] (other ++ againstInferred ++ [``Applications.Protected.Witness.reaches])
    (``Inferred.fifo :: fifo ++ inferred)
  checkPass env [``failedAtCut] (witnesses.take 4 ++ againstExplicit.take 1 ++ againstInferred)
    [``Report.preserved,``Protocol.Grows.saved,``Paths.queue]
  checkParts env [`ProtocolPrefixCompare] openBlocks
    [``client,``Explicit.cell,``Explicit.fifo,``Inferred.cell,``Inferred.fifo]
  for roots in [[``Explicit.cell],[``Explicit.fifo],[``Explicit.cell,``Explicit.fifo],
                [``Inferred.cell],[``Inferred.fifo],[``Inferred.cell,``Inferred.fifo]] do
    measure env roots

end Audit
end ProtocolCheck.Prefix
