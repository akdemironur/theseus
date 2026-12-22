import TemplateSeries

/-! One actual pair of updates in a linked program, in the order of the
    two source statements. The intermediate store includes the new sum
    and the old counter. Both are needed before the second write. -/
namespace Theseus.Tests.InferSeries
open Logic Logic.Indexed Framework Framework.Recurrence RecurrenceCases RecurrenceSeries

def addTo (e : Env) (m : Memory) (b : Block) (y x : Int) : Memory :=
  put m e.vars.total b (.num (y + series.pair.input.eval x))

inductive Tick (e : Env) (x : Int) (m : Memory) : Memory → Prop
  | sumThenCount {b c y}
      (sum : Slot m e.vars.total b e.vars.gy .int .live (.num y))
      (count : Slot (addTo e m b y x) e.vars.counter c e.vars.gx .int .live (.num x)) :
      Tick e x m (put (addTo e m b y x) e.vars.counter c (.num (x+2)))

variable {p : Program} {e : Env} {m out : Memory} {x : Int} {n : Nat} {u : Point}

theorem Tick.changes (h : Tick e x m out) : Changes m out 0 e.vars.writes := by
  cases h with
  | sumThenCount sum count =>
    exact (Changes.write sum _ (.inr rfl)).trans (Changes.write count _ (.inl rfl))

theorem checkGuard (state : StateAt e n u m) :
    OrdinaryEval p series.guard m (boolean (decide (u.x < (n : Int)))) m := by
  obtain ⟨b,x⟩ := state.locals.x
  obtain ⟨c,y⟩ := state.limit
  let read := fun (id pos : String) =>
    Expr.cast (r pos) "LValueToRValue" (.var (l pos) id)
  let pos := "tests/framework/synthesis/Recurrence.hpp:7:10"
  let pos' := "tests/framework/synthesis/Recurrence.hpp:7:14"
  change OrdinaryEval p (.binary ⟨.bool,.prvalue,pos⟩ "<"
    (read series.pair.x pos) (read "d11" pos')) m _ _
  exact OrdinaryEval.plain (Eval.binary
    (eval_read (Eval.var state.locals.count) x (by simp))
    (eval_read (Eval.var state.lookup) y (by simp)) rfl rfl rfl rfl)

theorem stepAt (state : StateAt e n u m) (safe : series.pair.Safe u) :
    ∃ out, CheckedExec p (.block series.pair.code) m out ∧
      StateAt e n (series.pair.step u) out ∧ Tick e u.x m out := by
  let q := e.vars
  obtain ⟨a,first⟩ := state.locals.x
  obtain ⟨b,second⟩ := state.locals.y
  let value := Value.num (u.y + series.pair.input.eval u.x)
  let mid := addTo e m b u.y u.x
  obtain ⟨c,prior⟩ := second.frame first state.locals.different.symm value
  let last := put mid q.counter c (.num (u.x+2))
  have pair : Tick e u.x m last := .sumThenCount second prior
  have x : Slot m.enter q.counter a q.gx .int .live (.num u.x) := first.transport rfl first.runtime
  have y : Slot m.enter q.total b q.gy .int .live (.num u.y) := second.transport rfl second.runtime
  have active : Slot mid.enter q.counter c q.gx .int .live (.num u.x) :=
    prior.transport rfl prior.runtime
  have accumulate : Exec p series.pair.accumulate m.enter mid.enter :=
    Exec.discard (eval_increase rfl
      (Input.execute (input := series.pair.input) (id := series.pair.x) (pos := series.pair.read)
        (show m.enter.lookup series.pair.x = _ from state.locals.count) x safe.rhs)
      (Eval.var (show m.enter.lookup series.pair.y = _ from state.locals.sum)) y safe.total)
  have literal : Eval p (.lit (r series.pair.stride) 2) mid.enter (.num 2) mid.enter :=
    Eval.lit
  have inc : Exec p series.pair.count mid.enter last.enter :=
    Exec.discard (eval_increase rfl literal
      (Eval.var (show mid.enter.lookup series.pair.x = _ from state.locals.count)) active safe.count)
  have latest : Slot mid q.total {b with cells := b.cells.insert q.total.index value} q.gy .int .live value :=
    second.after trivial
  refine ⟨last,?_,⟨⟨state.locals.different,state.locals.count,state.locals.sum,⟨_,prior.after trivial⟩,
    prior.frame latest state.locals.different _⟩,state.lookup,?_⟩,pair⟩
  · intro k vs _
    exact Arguments.block.trans ((accumulate _ _).trans ((inc _ _).trans
      (Arguments.leave (m := last.enter) rfl)))
  · obtain ⟨_,slot⟩ := state.limit
    exact ⟨_,slot.transport (pair.changes.same _ (Array.getElem?_eq_some_iff.mp slot.present).choose
      e.outside) slot.runtime⟩

#print axioms stepAt
end Theseus.Tests.InferSeries
