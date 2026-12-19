import Theseus.Library.Mini.RelocateStore
import Theseus.Library.Mini.Addition

/-! The allocation check is the only potentially throwing operation
in a preallocation iteration. Even on refusal its private receiver
has been retired before unwinding the empty iteration scope. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

abbrev allocTest := loopTest allocationTest allocateBody .skip
abbrev allocAgain := Instr.again allocationTest allocateBody .skip
def restCode (k : Code) : Code :=
  .drop :: .exec install :: .exec increase :: .leave :: allocAgain :: k

def charged (m : Memory) (q : State) (b : Budget) :=
  Method.padded (Charge.allocation.updated m q.plan b) 1

def error (m : Memory) := Dynamic.install (Method.padded m 1) (Dynamic.Rollback.errorBlock 71)
def zero (m : Memory) : Item := ⟨m.blocks.size+1,0⟩

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {b : Budget}
  {k : Code} {vs : Stack}

theorem Pair.guard (f : Pair m s q t u b) :
    Eval p allocationTest m (boolean (u.size < q.size)) m := by
  have eq : decide ((u.size : Int) < (q.size : Int)) = decide (u.size < q.size) := by simp
  rw [← eq]
  exact Eval.binary (f.tmp.vector.read .count f.lookup "131:12")
    ((f.context.inside f.original.vector).loadCount "131:20") rfl rfl rfl rfl

theorem Pair.enter (f : Pair m s q t u b) :
    To p (.live (.exec allocateBody :: allocAgain :: k) vs m)
      (.live (.invoke (Source.info "132:7" .void) allocationName [0] :: restCode k)
        (.ptr q.plan.loc :: vs) m.enter) := by
  let recv := Source.addr "132:7" planTy
    (Source.deref "132:7" planTy (Source.load "132:7" Source.plan))
  refine Arguments.block.trans ?_
  refine To.step (u := .live (.eval (.call (Source.info "132:7" .void) allocationName [recv]) ::
    restCode k) vs m.enter) rfl rfl ?_
  have read := (f.context.enter.inside f.original.enter.vector).loadPlan "132:7" (p := p)
  have call : Eval p recv m.enter (.ptr q.plan.loc) m.enter :=
    Object.addressOf (Eval.dereference read f.plan.enter.layout.direct.designate)
      f.plan.enter.layout.direct.address
  exact Arguments.call1.trans (call _ _)

theorem Pair.stop (link : Header.Linked library p) (f : Pair m s q t u b)
    (denied : b.allocations = 0) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+2 ≤ 2^31) :
    To p (.live (.exec allocateBody :: allocAgain :: k) vs m)
      (.live (.propagate (Catch.object (m.blocks.size+1)) :: allocAgain :: k) vs (error m)) := by
  refine f.enter.trans ?_
  refine (Charge.exception .allocation (order := [0]) (vs := vs) (k := restCode k)
    (stack := .ptr q.plan.loc :: vs) link f.plan.enter denied rfl (ordinary _ _)
    room (safe _)).trans ?_
  exact Arguments.propagate rfl rfl

theorem Pair.paid (f : Pair m s q t u b) :
    PlanAt (charged m q b) q.plan (b.spend .allocation) ∧
    Changes m (charged m q b) 1 q.plan.owns := by
  obtain ⟨plan,step⟩ := Charge.update .allocation f.plan
  exact ⟨plan.padded,step.trans (Changes.holes _ 1 _)⟩

theorem Pair.charge (link : Header.Linked library p) (f : Pair m s q t u b)
    (ok : b.allocations ≠ 0) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.exec allocateBody :: allocAgain :: k) vs m)
      (.live (.exec install :: .exec increase :: .leave :: allocAgain :: k)
        vs (charged m.enter q b)) := by
  refine f.enter.trans ?_
  refine (Charge.success .allocation (order := [0]) (vs := vs) (k := restCode k)
    (stack := .ptr q.plan.loc :: vs) link f.plan.enter f.legal ok rfl (ordinary _ _) room).trans ?_
  exact Segment.one rfl rfl

theorem Pair.block (f : Pair m s q t u b) : Pair m.enter s q t u b :=
  ⟨f.original.enter,f.tmp.enter,f.plan.enter,f.legal,f.shared,f.space,f.apart,f.lookup,f.context.enter⟩

end Theseus.Library.Mini.Relocate
