import Theseus.Library.Mini.AppendSyntax
import Theseus.Library.Mini.TrackedCreator
import Theseus.Library.Mini.Context

/-! The allocation policy call in append precedes both the new-expression
and evaluation of the destination. Its successful path spends a credit
even if copying subsequently throws. -/
namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

def arg (src : Item) := Method.Arg.record "d16" trackedCls src.loc
abbrev localAt (m : Memory) (s : Site) (src : Item) := localMem s (arg src) m
def exit (k : Code) : Code := .leave :: .endCall appendName .void :: k
def writes (k : Code) : Code := .exec Source.appendWrite :: .exec Source.appendInc :: exit k
def tail (k : Code) : Code := .drop :: writes k

def charged (m : Memory) (s : Site) (q : State) (src : Item) (b : Budget) :=
  Method.padded (Charge.allocation.updated (localAt m s src) q.plan b) 1

variable {m : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code}

theorem check (link : Header.Linked library p) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i appendName order :: k) stack m)
      (.live (.invoke (Source.info "58:5" .void) allocationName [0] :: tail k)
        (.ptr q.plan.loc :: vs) (localAt m s src)) := by
  have r := h.layout.vector.direct
  obtain ⟨_,root,_⟩ := borrow.root
  refine (Method.enter (arg := arg src) (code := Source.append.body) (cls := cls) (result := .void)
    rfl (Source.append_def link) ordinary h.runtime room ⟨_,root.element⟩
    r.mostDerived (r.checkCall (.inl rfl)) r.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  let recv := Source.addr "58:5" planTy (Source.deref "58:5" planTy (Source.load "58:5" Source.plan))
  refine To.step (u := .live (.eval (.call (Source.info "58:5" .void) allocationName [recv]) ::
    tail k) vs (localAt m s src)) rfl rfl ?_
  have inside := h.vector.inside (arg := arg src) (by change "d16" ≠ "this"; decide)
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.runtime)
  have call : Eval p recv (localAt m s src) (.ptr q.plan.loc) (localAt m s src) :=
    Object.addressOf (Eval.dereference (inside.loadPlan _) current.layout.direct.designate)
      current.layout.direct.address
  exact Arguments.call1.trans (call _ _)

theorem size : (localAt m s src).blocks.size = m.blocks.size + 1 := by
  simp [localAt,localMem,Method.frame,Method.Arg.attach,arg,Memory.enter]

theorem paid (plan : PlanAt m q.plan b) :
    PlanAt (charged m s q src b) q.plan (b.spend .allocation) ∧
    Changes (localAt m s src) (charged m s q src b) 1 q.plan.owns := by
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime plan.destroyed.runtime)
  obtain ⟨updated,h⟩ := Charge.update .allocation current
  exact ⟨updated.padded,h.trans (Changes.holes _ 1 _)⟩

theorem charge (link : Header.Linked library p) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i appendName order :: k) stack m)
      (.live (writes k) vs (charged m s q src b)) := by
  refine (check link h plan borrow hd ordinary (by omega)).trans ?_
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.runtime)
  refine (Charge.success .allocation (order := [0]) (vs := vs) (k := tail k)
    (stack := .ptr q.plan.loc :: vs) link current legal ok rfl (ordinary _ _)
    (by rw [size]; exact room)).trans ?_
  exact Segment.one rfl rfl

theorem read (plan : PlanAt m q.plan b) :
    Eval p Source.appendArg (charged m s q src b).enter (.loc src.loc) (charged m s q src b).enter := by
  apply Eval.var
  simp only [Memory.lookup,Memory.enter,(paid (src := src) plan).2.scopes]
  rfl

theorem retained (plan : PlanAt m q.plan b) (borrow : Tracked.Members m q.plan src)
    (apart : ∀ j, src.owns j → ¬q.plan.owns j) :
    Tracked.Members (charged m s q src b) q.plan src := by
  have current : Tracked.Members (localAt m s src) q.plan src :=
    borrow.transport (fun _ _ lt => Method.prior lt) (Method.runtime borrow.plan.runtime)
  obtain ⟨updated,effect⟩ := paid (s := s) (src := src) plan
  exact current.transport (fun j hit lt => effect.same j lt (apart j hit)) updated.destroyed.runtime

end Theseus.Library.Mini.Append
