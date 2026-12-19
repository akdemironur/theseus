import Theseus.Library.Mini.GrowthFields
import Theseus.Library.Mini.PlanCall

/-! The actual allocation hook follows member initialization and precedes
table allocation. At zero, it exits with a live integer exception. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {g : Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Budget} {ref bound : Expr}

def assign := Stmt.eval (.binary (Source.info "54:5" tableTy .lvalue) "="
  (Source.field "54:5" Source.data) Source.newSlots)
def tail (g : Growth) (i : Info) (k : Code) :=
  Instr.drop :: .exec assign :: .leave :: g.endCtor i k

def charged (g : Growth) (b : Budget) :=
  Method.padded (Charge.allocation.updated g.inside g.r b) 1
def aborted (g : Growth) := install (Method.padded g.inside 1) (errorBlock 71)

@[simp] theorem inside_size (g : Growth) : g.inside.blocks.size = g.f.bs.size+7 :=
  g.size 4

theorem insidePlan (plan : PlanAt g.f.before g.r b) : PlanAt g.inside g.r b :=
  plan.transport (fun j _ lt => g.earlier 4 j lt) plan.destroyed.runtime

theorem dispatch (plan : PlanAt g.f.before g.r b) (ordinary : Object.Ordinary k) :
    dispatchPhase g.inside (.loc g.r.loc) (g.tail i k) = .loc g.r.loc := by
  have lt : g.r.root < g.f.bs.size :=
    (Array.getElem?_eq_some_iff.mp plan.layout.direct.present).choose
  have ne : (Value.loc g.f.site.loc == .loc g.r.loc) = false := by
    change (g.f.bs.size == g.r.root && true) = false
    simp [Nat.ne_of_gt lt]
  have obj := (active plan).layout.direct
  have recv : g.inside.receiver (.loc g.f.site.loc) =
      .ok (g.f.site.loc,g.f.site.header .constructing) := obj.recordAt
  have whole : g.inside.mostDerived (.loc g.f.site.loc) = .ok (.loc g.f.site.loc) := by
    simp only [Memory.mostDerived,recv,obj.derived,Option.getD_none,obj.element,Bind.bind,Except.bind]
    rfl
  simp only [dispatchPhase,tail,endCtor,Fresh.next,List.findSome?,whole,Except.toOption,ne,
    Bind.bind,Option.bind]
  exact ordinary _ _

theorem paid (plan : PlanAt g.f.before g.r b) :
    PlanAt (g.charged b) g.r (b.spend .allocation) ∧ Changes g.inside (g.charged b) 1 g.r.owns := by
  obtain ⟨updated,step⟩ := Charge.update .allocation (insidePlan plan)
  exact ⟨updated.padded,step.trans (Changes.holes _ 1 _)⟩

theorem check (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+7 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.invoke (Source.info "53:5" .void) allocationName [0] :: g.tail i k)
        (.ptr g.r.loc :: vs) g.inside) := by
  refine (launch link plan room type reference count).trans ((fields plan).trans ?_)
  let recv := Source.addr "53:5" planTy
    (Source.deref "53:5" planTy (Source.load "53:5" Source.plan))
  refine To.step (u := .live (.eval (.call (Source.info "53:5" .void) allocationName [recv]) ::
    g.tail i k) vs g.inside) rfl rfl ?_
  have obj : Inside g.inside g.f.site g.initial .constructing :=
    ⟨active plan,g.self,rfl,loadReceiver (g.receiver 4)⟩
  have current := (insidePlan plan).layout.direct
  have call : Eval p recv g.inside (.ptr g.r.loc) g.inside :=
    Object.addressOf (Eval.dereference (obj.loadPlan _) current.designate) current.address
  exact Arguments.call1.trans (call _ _)

theorem charge (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (legal : b.Legal) (ok : b.allocations ≠ 0) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.exec assign :: .leave :: g.endCtor i k) vs (g.charged b)) := by
  refine (check link plan (by omega) type reference count).trans ?_
  refine (Charge.success .allocation (order := [0]) (vs := vs) (k := g.tail i k)
    (stack := .ptr g.r.loc :: vs) link (insidePlan plan) legal ok rfl
    (dispatch plan ordinary) (by rw [inside_size]; omega)).trans ?_
  exact Segment.one rfl rfl

theorem raise (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (zero : b.allocations = 0)
    (safe : escapesCleanup g.ex k = false) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.propagate g.ex :: g.tail i k) vs g.aborted) := by
  refine (check link plan (by omega) type reference count).trans ?_
  have step := Charge.exception .allocation (i := Source.info "53:5" .void)
    (order := [0]) (vs := vs) (k := g.tail i k) (stack := .ptr g.r.loc :: vs)
    link (insidePlan plan) zero rfl (dispatch plan ordinary) (by rw [inside_size]; exact room)
    (by rw [inside_size]; exact safe)
  rw [inside_size] at step
  exact step

end Theseus.Library.Mini.Growth
