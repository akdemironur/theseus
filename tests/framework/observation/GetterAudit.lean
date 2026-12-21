import MeasuredCount
import MeasuredReset
import MaintenanceClient
import tests.framework.AuditParts
import Theseus.Framework.ProofData

/-! Apply the public two-read caller to each edited program. The consumer
    must use its own current selection and the stored proof abstraction.
    The original proof module is absent from this environment. -/
noncomputable section
namespace Maintenance
open Theseus Theseus.Logic Theseus.Library Observers

def CallsA (p : Program) (name : String) : Prop :=
  ∀ site n, Accumulator.Bound n → Twice p name site.loc (.num n)
    (fun γ => Accumulator.own γ site n) (fun m => Accumulator.Supports m site)

def CallsB (p : Program) (name : String) : Prop :=
  ∀ (s : Unique.Site) (h : Unique.Holding), Twice p name s.loc (Unique.ptr (Unique.targetOf h))
    (fun γ => tickets γ (OwnerDestroy.resources s h))
    (fun m => OwnerDestroy.Supports m s (Unique.targetOf h))

theorem linksA : CallsA Pair.editA Pair.Edits.getA.key := by
  intro site n bounded
  apply twice
  intro m live γ i k vs
  exact retainedA m site n live bounded γ i [0] _ vs k rfl

theorem linksB : CallsB Pair.editB Pair.Edits.getB.key := by
  intro s h
  apply twice
  intro m live γ i k vs
  exact retainedB m s h live γ i [0] _ vs k rfl

theorem rejectA :
    let fn := {Pair.Edits.getA.fn with body := Stmt.skip}
    let p := {Pair.editA with funcs := Pair.editA.funcs.set 2 fn}
    ∀ (d : Framework.Definition p) (f : Framework.Member p), ¬ Selected a d f := by
  intro fn p d f sel
  exact Observers.stale.2 sel.binding

theorem rejectB :
    let p := {Pair.editB with funcs := Pair.editB.funcs ++ [Pair.Edits.getB.fn]}
    ∀ (d : Framework.Definition p) (f : Framework.Member p), ¬ Selected b d f := by
  intro p d f sel
  exact Observers.duplicate.2 sel.binding

#print axioms linksA
#print axioms linksB
#print axioms rejectA
#print axioms rejectB
end Maintenance
end

namespace GetterAudit
open Lean Theseus.Framework Theseus.Framework.Revalidate Theseus.Tests

private def abstractA : Prop :=
  ∀ {p : Theseus.Program} (d : Definition p) (f : Member p),
    Observers.Selected Observers.a d f → Observers.GoalA p d.key

private def abstractB : Prop :=
  ∀ {p : Theseus.Program} (d : Definition p) (f : Member p),
    Observers.Selected Observers.b d f → Observers.GoalB p d.key

private structure Input where
  owner : Name
  file : String
  retained : Name
  getter : Name
  general : Name
  goal : Name
  current : Name
  method : Name
  field : Name
  linked : Name
  required : List Name
  forbidden : List Name

private def count : Input :=
  ⟨`MeasuredCount,"getterA.dag.json",``Observers.retainedA,``Observers.a,``abstractA,
    ``Observers.GoalA,``Pair.editA,``Pair.Edits.getA,``Observers.editedFieldA,``Maintenance.linksA,
    [``Pair.a,``Observers.loadA,``Observers.preserveA,``Accumulator.Supports.read],
    [``Pair.b,``Pair.editB,``Observers.loadB,``Observers.retainedB,``Maintenance.linksB]⟩

private def reset : Input :=
  ⟨`MeasuredReset,"getterB.dag.json",``Observers.retainedB,``Observers.b,``abstractB,
    ``Observers.GoalB,``Pair.editB,``Pair.Edits.getB,``Observers.editedFieldB,``Maintenance.linksB,
    [``Pair.b,``Observers.loadB,``Observers.preserveB,``OwnerDestroy.Supports.read],
    [``Pair.a,``Pair.editA,``Observers.loadA,``Observers.retainedA,``Maintenance.linksA]⟩

private def unique (env : Environment) (owner n : Name) : CoreM Unit := do
  let some i := env.getModuleIdxFor? n | throwError "missing import for {n}"
  unless env.header.moduleNames[i.toNat]! == owner &&
      (env.header.moduleData.filter (·.constNames.contains n)).size == 1 do
    throwError "wrong or ambiguous occurrence of {n}"

private def checked (env : Environment) (value expected : Expr) : CoreM Unit := do
  if value.hasSorry || value.hasFVar || value.hasMVar || value.hasLooseBVars ||
      value.hasLevelParam then throwError "open observer term"
  let .ok ty := Kernel.check env {} value | throwError "kernel rejected observer term"
  unless Kernel.isDefEqGuarded env {} ty expected do throwError "wrong observer judgment"

private def payload (p : Input) (body : Expr) : Except String Expr := do
  let .letE _ ty sel call _ := body | throw "expected a local selection"
  let args := #[mkConst p.getter,mkConst p.current,mkConst p.method,mkConst p.field]
  unless ty.equal (mkAppN (mkConst ``Observers.Selected) args) &&
      sel.isAppOfArity ``Observers.Selected.mk 12 do throw "wrong selection"
  let fn := call.getAppFn
  unless fn.isLambda && call.equal (mkApp4 fn (mkConst p.current) (mkConst p.method)
      (mkConst p.field) (mkBVar 0)) do throw "missing or detached application"
  return fn

private def inspect (env : Environment) (p : Input) : CoreM Unit := do
  unique env p.owner p.retained
  let some (.thmInfo th) := env.checked.get.find? p.retained
    | throwError "missing observer {p.retained}"
  let key := mkApp2 (mkConst ``Definition.key) (mkConst p.current) (mkConst p.method)
  let expected := mkApp2 (mkConst p.goal) (mkConst p.current) key
  unless th.levelParams.isEmpty && th.type.equal expected do
    throwError "changed observer type {p.retained}"
  checked env th.value expected
  -- Drop expression metadata only. Keep binder names, levels, argument
  -- order and the de Bruijn index of the actual selection argument.
  let body ← ofExcept (ProofData.decode (← ofExcept (ProofData.encode th.value)))
  let fn ← ofExcept (payload p body)
  let src : System.FilePath := ← getFileName
  let path := src.withFileName p.file
  unless (← path.symlinkMetadata).type == .file do throwError "expected regular observer file"
  let bytes ← IO.FS.withFile path .read (fun h => h.read 8388609)
  let encoded ← ofExcept (ProofData.encode fn)
  unless bytes == encoded.toUTF8 do throwError "different stored observer {p.retained}"
  checked env fn (mkConst p.general)
  -- Substitution here preserves the proof's type but bypasses the local
  -- evidence. Reject this even though the stored abstraction is unchanged.
  let .letE n t v app flag := body | throwError "lost selection"
  let detached := Expr.letE n t v ((app.instantiate1 v).liftLooseBVars 0 1) flag
  checked env detached expected
  let .error "missing or detached application" := payload p detached
    | throwError "accepted an unused local selection"
  let blocked := p.forbidden ++ [`Observers.Store,``Accumulator.getRule,``Accumulator.get,
    ``OwnerDestroy.destroyRule,``Count.Replay.exchanged,``OwnerReset.Replay.exchanged,
    ``Count.Replay.parent,``OwnerReset.Replay.parent,``Observers.stale,``Observers.duplicate,
    ``ProofData.decode,``ProofData.encode]
  let primitive := [``Observers.lift,``Observers.Selected.observe,``Observers.Selected.lookup]
    ++ p.required
  checkPass env fn.getUsedConstants.toList
    ([p.current,p.method,p.field,p.retained,``Maintenance.twice] ++ blocked) primitive
  checkPass env [p.retained] (``Maintenance.twice :: blocked)
    ([p.current,p.method,p.field,``Observers.Selected.mk] ++ primitive)
  checkPass env [p.linked] blocked [p.retained,``Maintenance.twice,p.current]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
run_meta do
  let env ← getEnv
  for mod in [`OldGetter,`GetterExport,`MaintenanceLink,`MaintenanceTrace,
      `ReceiptCount,`ReceiptReset,`ReceiptExport,`ReceiptAudit] do
    if env.header.moduleNames.contains mod then throwError "earlier proof import {mod}"
  unique env `MaintenanceClient ``Maintenance.twice
  checkParts env [`MaintenanceClient] [`Pair,`Observers,`Count,`OwnerReset,`Accumulator,`OwnerDestroy]
    [``Maintenance.twice]
  for p in [count,reset] do inspect env p
  checkPass env [``Maintenance.rejectA] [``Pair.editB,``Observers.retainedA]
    [``Observers.stale,``Pair.editA]
  checkPass env [``Maintenance.rejectB] [``Pair.editA,``Observers.retainedB]
    [``Observers.duplicate,``Pair.editB]
  let shared := [``Count.Replay.parent,``OwnerReset.Replay.parent,``File.parse,``File.propose,
    ``Plan.encode,``ChoiceTrace.collect,``Observers.retainedA,``Observers.retainedB]
  let required := [``Plan.Checked.exchange,``Plan.Checked.revalidate,``Plan.coverage,``Plan.readBack]
  checkPass env [``Count.Replay.exchanged]
    ([``Pair.editB,``Count.Counter.increment,``OwnerReset.Replay.exchanged] ++ shared)
    ([``Pair.editA,``Count.Cursor.advance,``Count.Counter.assign,``Count.Readable.compare] ++ required)
  checkPass env [``OwnerReset.Replay.exchanged]
    ([``Pair.editA,``OwnerReset.Replace.dropOld,``Count.Replay.exchanged] ++ shared)
    ([``Pair.editB,``OwnerReset.Nested.body,``OwnerReset.Replace.capture,
      ``OwnerReset.Replace.dropSaved,``OwnerReset.Replace.liftReplacement] ++ required)

end GetterAudit
