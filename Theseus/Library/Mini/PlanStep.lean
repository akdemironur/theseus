import Theseus.Library.Mini.PlanSyntax
import Theseus.Library.Mini.PlanOwnership
import Theseus.Library.Padding
import Theseus.Logic.Compound
import Theseus.Logic.ReturnRules
import Theseus.Logic.ManyRules

/-! Machine-level tests and writes in the two failure hooks. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {q : Plan} {b : Budget} {p : Program}

theorem PlanAt.build (root : Method.Direct m q.loc (q.header .live) planCls)
    (a : Slot m q.allocations (OneField.member q.root 0 .int (.num b.allocations))
      0 .int .live (.num b.allocations))
    (c : Slot m q.copies (OneField.member q.root 4 .int (.num b.copies))
      0 .int .live (.num b.copies))
    (d : Slot m q.destroyed (OneField.member q.root 8 .int (.num b.destroyed))
      0 .int .live (.num b.destroyed)) : PlanAt m q b :=
  ⟨⟨root,⟨_,a.present⟩,⟨_,c.present⟩,⟨_,d.present⟩⟩,a,c,d⟩

theorem PlanAt.padded (h : PlanAt m q b) {n : Nat} : PlanAt (Method.padded m n) q b :=
  h.transport (fun _ _ lt => Object.holes_at lt n) h.layout.direct.runtime

namespace Charge
open Source

def offset : Charge → Nat
  | .allocation => 0
  | .copy => 4

abbrev localPlan (m : Memory) (q : Plan) := Method.body planCls q.loc .none m

variable (c : Charge)

def cell (q : Plan) (b : Budget) := OneField.member q.root c.offset .int (.num (b.left c))
def write (m : Memory) (q : Plan) (b : Budget) :=
  put m (c.address q) (c.cell q b) (.num (b.left c - 1))

theorem slot (h : PlanAt m q b) :
    Slot m (c.address q) (c.cell q b) 0 .int .live (.num (b.left c)) := by
  cases c
  · exact h.allocations
  · exact h.copies

theorem location (h : PlanAt m q b) (s : String) :
    Eval p (field s c.param planTy) (localPlan m q) (.loc (c.address q)) (localPlan m q) := by
  refine Eval.member (h.layout.direct.self (arg := .none) trivial) ?_
  cases c
  · exact h.layout.direct.inside.member (f := ⟨"d0",false,some q.allocations,0⟩) rfl rfl
  · exact h.layout.direct.inside.member (f := ⟨"d1",false,some q.copies,4⟩) rfl rfl

theorem read (h : PlanAt m q b) (s : String) :
    Eval p (load s c.param planTy) (localPlan m q) (.num (b.left c)) (localPlan m q) :=
  eval_read (c.location h s) (Method.slot (c.slot h)) (by simp)

theorem zeroTest (h : PlanAt m q b) :
    Eval p (c.test "==" c.pos.test c.pos.zero) (localPlan m q)
      (boolean (b.left c == 0)) (localPlan m q) := by
  have zero : Eval p (.lit (info c.pos.zero) 0) (localPlan m q) (.num 0) (localPlan m q) := by cases c <;> exact Eval.lit
  exact Eval.binary (c.read h _) zero rfl rfl (by cases c <;> rfl) rfl

theorem positiveTest (h : PlanAt m q b) :
    Eval p (c.test ">" c.pos.positive c.pos.rhs) (localPlan m q)
      (boolean (b.left c > 0)) (localPlan m q) := by
  have zero : Eval p (.lit (info c.pos.rhs) 0) (localPlan m q) (.num 0) (localPlan m q) := by cases c <;> exact Eval.lit
  exact Eval.binary (c.read h _) zero rfl rfl (by cases c <;> rfl) rfl

theorem written (h : PlanAt m q b) (pos : 0 < b.left c) :
    PlanAt (c.write m q b) q (b.spend c) := by
  rw [Budget.spend,ite_eq_left pos]
  cases c
  · exact .build (h.layout.direct.transport (by simp [write,put,address,Plan.loc]) h.layout.direct.runtime)
      (h.allocations.after (w := .num (b.allocations-1)) trivial)
      (h.copies.transport (by simp [write,put,address,Plan.copies]) h.copies.runtime)
      (h.destroyed.transport (by simp [write,put,address,Plan.destroyed]) h.destroyed.runtime)
  · exact .build (h.layout.direct.transport (by simp [write,put,address,Plan.loc]) h.layout.direct.runtime)
      (h.allocations.transport (by simp [write,put,address,Plan.allocations]) h.allocations.runtime)
      (h.copies.after (w := .num (b.copies-1)) trivial)
      (h.destroyed.transport (by simp [write,put,address,Plan.destroyed]) h.destroyed.runtime)

theorem decrement (h : PlanAt m q b) (ok : b.Legal) (pos : 0 < b.left c) :
    Exec p c.reduce (localPlan m q) (localPlan (c.write m q b) q) := by
  intro k vs
  refine Arguments.block.trans ?_
  have fits := ok.left_fits c
  have lhs : Eval p (field c.pos.change c.param planTy) (localPlan m q).enter
      (.loc (c.address q)) (localPlan m q).enter := by
    obtain ⟨a,name,load⟩ := Method.receiver (m := m) (cls := planCls) (a := q.loc) (arg := .none)
      trivial (by have := (Array.getElem?_eq_some_iff.mp h.layout.direct.present).choose; omega)
    have hear : (localPlan m q).enter.lookup "this" = .ok (.loc a) := name
    have direct : Method.Direct (localPlan m q).enter q.loc (q.header .live) planCls :=
      (h.layout.direct.inside (arg := .none)).transport rfl
        (Method.runtime (arg := .none) (cls := planCls) (a := q.loc) h.layout.direct.runtime)
    refine Eval.member (v := .loc q.loc) (Eval.dereference (v := .ptr q.loc) (Eval.cast (Eval.var hear) (by decide) ?_) ?_) ?_
    · exact load
    · exact (h.layout.direct.inside (arg := .none)).designate
    · cases c
      · exact direct.member (f := ⟨"d0",false,some q.allocations,0⟩) rfl rfl
      · exact direct.member (f := ⟨"d1",false,some q.copies,4⟩) rfl rfl
  have l : Slot (localPlan m q).enter (c.address q) (c.cell q b) 0 .int .live (.num (b.left c)) :=
    (Method.slot (arg := .none) (cls := planCls) (a := q.loc) (c.slot h)).transport rfl
      (Method.runtime (arg := .none) (cls := planCls) (a := q.loc) h.layout.direct.runtime)
  have one : Eval p (.lit (info c.pos.one) 1) (localPlan m q).enter (.num 1) (localPlan m q).enter := by cases c <;> exact Eval.lit
  refine (Exec.discard (eval_subtract rfl one lhs l (by unfold Fits at *; omega)) _ _).trans ?_
  unfold write localPlan
  rw [← Method.put_body (c.slot h)]
  exact To.leave rfl

end Charge
end Theseus.Library.Mini
