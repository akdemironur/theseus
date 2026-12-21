import RecurrenceCases

/-! The complete selected series loop, from its loop-entry slots to the
final failed guard. The parameter remains readable, both locals retain
their identities, the caller frame survives and no slot is charged. -/
namespace Theseus.Tests.RecurrenceSeries
open Framework Framework.VC Framework.Recurrence Logic Logic.Indexed RecurrenceSource
open RecurrenceCases

structure Env where
  vars : Slots
  bound : Addr
  gen : Nat
  outside : ¬ vars.writes bound.block

structure StateAt (e : Env) (n : Nat) (u : Point) (m : Memory) : Prop where
  locals : e.vars.Live series.pair u m
  lookup : m.lookup "d11" = .ok (.loc e.bound)
  limit : ∃ b, Slot m e.bound b e.gen .int .live (.num n)

variable {e : Env} {n i : Nat} {u : Point} {m : Memory}

theorem guard (state : StateAt e n u m) :
    OrdinaryEval program series.guard m (boolean (decide (u.x < (n : Int)))) m := by
  obtain ⟨b,x⟩ := state.locals.x
  obtain ⟨c,y⟩ := state.limit
  let read := fun (id pos : String) =>
    Expr.cast (r pos) "LValueToRValue" (.var (l pos) id)
  let pos := "tests/framework/synthesis/Recurrence.hpp:7:10"
  let pos' := "tests/framework/synthesis/Recurrence.hpp:7:14"
  change OrdinaryEval program (.binary ⟨.bool,.prvalue,pos⟩ "<"
    (read series.pair.x pos) (read "d11" pos')) m _ _
  exact OrdinaryEval.plain (Eval.binary
    (eval_read (Eval.var state.locals.count) x (by simp))
    (eval_read (Eval.var state.lookup) y (by simp)) rfl rfl rfl rfl)

/-- Execution takes place under the block's extra empty scope. The
machine proves its exact removal, including the absence of exits. -/
theorem body (state : StateAt e n u m) (inv : series.pair.Closed RecurrenceCases.zero i u) (bound : i < 25000) :
    ∃ out, CheckedExec program (.block series.pair.code) m out ∧
      StateAt e n (series.pair.step u) out ∧ Changes m out 0 e.vars.writes := by
  have inside : e.vars.Live series.pair u m.enter := by
    obtain ⟨b,x⟩ := state.locals.x
    obtain ⟨c,y⟩ := state.locals.y
    exact ⟨state.locals.different,state.locals.count,state.locals.sum,
      ⟨b,x.transport rfl x.runtime⟩,⟨c,y.transport rfl y.runtime⟩⟩
  obtain ⟨_,⟨blocks,scopes⟩,effect,_⟩ := seriesStep inv bound inside
  have eq : scopes = {} :: m.scopes := effect.footprint.scopes
  subst scopes
  let out : Memory := ⟨blocks,m.scopes⟩
  have keep : Changes m out 0 e.vars.writes :=
    ⟨rfl,effect.footprint.size,effect.footprint.retired,effect.footprint.dead,
      effect.footprint.shape,effect.footprint.same⟩
  obtain ⟨b,x⟩ := effect.live.x
  obtain ⟨c,y⟩ := effect.live.y
  refine ⟨out,?_,⟨⟨effect.live.different,effect.live.count,effect.live.sum,
    ⟨b,x.transport rfl x.runtime⟩,⟨c,y.transport rfl y.runtime⟩⟩,state.lookup,?_⟩,keep⟩
  · intro k vs _
    exact Arguments.block.trans ((effect.path _ _).trans (Arguments.leave (m := out.enter) rfl))
  · obtain ⟨b,slot⟩ := state.limit
    exact ⟨b,slot.transport (keep.same _ (Array.getElem?_eq_some_iff.mp slot.present).choose
      e.outside) slot.runtime⟩

def total (n : Nat) := (n + 1) / 2
def answer (n : Nat) : Int :=
  let k := (total n : Int)
  3*k*k - 2*k

structure Index where
  time : Nat
  value : Point

def plan (e : Env) (n : Nat) (entry : Memory) : Plan Index Int where
  valid a _ := series.pair.Closed RecurrenceCases.zero a.time a.value ∧ a.time ≤ total n
  footprint a m := StateAt e n a.value m ∧ Changes entry m 0 e.vars.writes
  rank a := intervalRank n a.value
  slots _ := 0
  value _ := answer n
  tested a m flag v := flag = decide (a.value.x < (n : Int)) ∧ v = m
  move a m _ b w := b = ⟨a.time+1,series.pair.step a.value⟩ ∧
    StateAt e n b.value w ∧ Changes m w 0 e.vars.writes

theorem traverse {k : Code} {vs : Stack} (state : StateAt e n RecurrenceCases.zero m) (bound : n ≤ 50000)
    (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal program seriesSite.statement m k vs (answer n) 0
      (fun y out => StateAt e n ⟨2*(total n : Int),y⟩ out)
      (fun _ out => Changes m out 0 e.vars.writes) := by
  refine Plan.run (test := series.guard) (step := .block series.pair.code)
    seriesSite (plan e n m) ⟨0,RecurrenceCases.zero⟩ rfl phase ⟨series.pair.initial _,Nat.zero_le _⟩
    ⟨state,Changes.refl _ _⟩ rfl rfl room ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl)
    ?_ ?_ ?_ ?_
  · intro a u ok
    exact ⟨_,_,⟨rfl,rfl⟩,guard ok.owns.1⟩
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    have more := of_decide_eq_true test.symm
    have eq := (seriesFormula ok.holds.1).1
    obtain ⟨w,run,current,step⟩ := body ok.owns.1 ok.holds.1 (by omega)
    exact ⟨_,w,run,rfl,current,step⟩
  · intro a u v b w h
    have more := of_decide_eq_true h.checked.1.symm
    have eq := (seriesFormula h.holds.1).1
    obtain ⟨rfl,_⟩ := h.change
    refine ⟨series.pair.preserve h.holds.1,?_⟩
    change a.time + 1 ≤ (n+1)/2
    omega
  · intro a u v b w h
    exact ⟨h.change.2.1,h.owns.2.trans h.change.2.2⟩
  · intro a u v b w h
    obtain ⟨rfl,_⟩ := h.change
    exact intervalDrop (w := series.pair) (of_decide_eq_true h.checked.1.symm)
      (by change (0 : Int) < 2; decide)
  · intro _ _ _ _ _ h
    exact h.change.2.2.size
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    have stop := of_decide_eq_false test.symm
    have bound : a.time ≤ (n+1)/2 := ok.holds.2
    obtain ⟨x,y⟩ := seriesFormula ok.holds.1
    have eq : a.time = total n := by unfold total; omega
    have result : a.value = ⟨2*(total n : Int),answer n⟩ := by
      unfold answer
      rw [← eq,← x,← y]
    exact result ▸ ok.owns.1
  · intro _ _ _ h
    exact h.checked.2.symm ▸ h.owns.2
  · intro _ _ _ h
    exact congrArg (fun u : Memory => u.blocks.size) h.checked.2

#print axioms traverse

end Theseus.Tests.RecurrenceSeries
