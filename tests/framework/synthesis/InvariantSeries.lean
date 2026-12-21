import InvariantCases
import RecurrenceSeriesCall

/-! Replace only mathematical validity and rank in the explicit series
plan. The typed control tests, guards, body code, frame, expected result
and cost remain the same. -/
namespace Theseus.Tests.InvariantSeries
open Framework Framework.VC Framework.Recurrence Framework.Invariant Logic Logic.Indexed
open RecurrenceSource RecurrenceCases InvariantCases RecurrenceSeries

variable {m : Memory} {e : Env} {n : Nat} {a : Index} {k : Code} {vs : Stack}

def view (n : Nat) (a : Index) : Invariant.View Nat := scalar n a.time a.value

def valid (n : Nat) (a : Index) := scalarProposal.Holds scalarTask (view n a)

def inferred (e : Env) (n : Nat) (m : Memory) : Plan Index Int :=
  {plan e n m with valid := fun a _ => valid n a, rank := fun a => scalarProposal.measure (view n a)}

/-- The bound on overshoot and equality at the scalar read are
both projections from the surviving conjunction. -/
theorem facts (h : valid n a) :
    a.value.x = 2*a.time ∧ 4*a.value.y = 3*a.value.x*a.value.x-4*a.value.x ∧
      a.value.x ≤ (n : Int)+1 := by
  have ok := scalarReplay.laws.read h
  have y : 2 * 2 * a.value.y = 3 * a.value.x * a.value.x + scalarC * a.value.x := ok.numeric.total
  rw [InvariantCases.picks.1] at y
  have high : a.value.x ≤ (n : Int)+2-1 := ok.shape
  exact ⟨ok.numeric.count,by omega,by omega⟩

/-- Bridge to the existing local machine rule. The induction step
uses the new conservation law directly, independent of this bridge. -/
theorem localRule (h : valid n a) :
    series.pair.Closed RecurrenceCases.zero a.time a.value := by
  obtain ⟨x,y,_⟩ := facts h
  refine ⟨by change a.value.x = 0 + 2*a.time; omega,?_⟩
  change 2*(a.value.y-0) = 2*(a.time:Int)*(3*0+1) + 3*2*a.time*((a.time:Int)-1)
  grind

theorem advance (h : valid n a) (more : decide (a.value.x < (n : Int)) = true) :
    let b : Index := ⟨a.time+1,series.pair.step a.value⟩
    valid n b ∧ scalarProposal.measure (view n b) < scalarProposal.measure (view n a) :=
  scalarReplay.advance h (by intro bad; contradiction) more

theorem traverse (state : StateAt e n RecurrenceCases.zero m) (bound : n ≤ 50000)
    (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal program seriesSite.statement m k vs (answer n) 0
      (fun y out => StateAt e n ⟨2*(total n : Int),y⟩ out)
      (fun _ out => Changes m out 0 e.vars.writes) := by
  refine Plan.run (test := series.guard) (step := .block series.pair.code)
    seriesSite (inferred e n m) ⟨0,RecurrenceCases.zero⟩ scalarReplay.bound.replay phase
    (scalarReplay.laws.start n ([] : List Nat)) ⟨state,Changes.refl _ _⟩ rfl rfl room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u ok
    exact ⟨_,_,⟨rfl,rfl⟩,guard ok.owns.1⟩
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    have more := of_decide_eq_true test.symm
    have eq := (facts ok.holds).1
    obtain ⟨w,run,current,step⟩ := body ok.owns.1 (localRule ok.holds) (by omega)
    exact ⟨_,w,run,rfl,current,step⟩
  · intro a u v b w h
    obtain ⟨rfl,_⟩ := h.change
    exact (advance h.holds h.checked.1.symm).1
  · intro a u v b w h
    exact ⟨h.change.2.1,h.owns.2.trans h.change.2.2⟩
  · intro a u v b w h
    obtain ⟨rfl,_⟩ := h.change
    exact (advance h.holds h.checked.1.symm).2
  · intro _ _ _ _ _ h
    exact h.change.2.2.size
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    have stop := of_decide_eq_false test.symm
    obtain ⟨x,y,cap⟩ := facts ok.holds
    have eq : a.time = total n := by unfold total; omega
    have ans : a.value.y = answer n := by
      unfold answer
      rw [← eq]
      grind
    have result : a.value = ⟨2*(total n : Int),answer n⟩ := by rw [← eq,← x,← ans]
    exact result ▸ ok.owns.1
  · intro _ _ _ h
    exact h.checked.2.symm ▸ h.owns.2
  · intro _ _ _ h
    exact congrArg (fun u : Memory => u.blocks.size) h.checked.2

open RecurrenceActivation

theorem call {i : Info} {order : List Nat} {args : Stack}
    (runtime : m.constantFloor = none) (nz : m.blocks.size ≠ 0)
    (bound : n ≤ 50000) (room : m.blocks.size + 3 ≤ 2^31)
    (phase : Object.Ordinary k) (given : gather order args = ([.num n],vs)) :
    ∃ out, Changes m out 3 (fun _ => False) ∧
      To program (.live (.invoke i seriesDecl.key order :: k) args m)
        (.live k (.num (answer n) :: vs) out) := by
  let a := callBase m n
  have bind : bindParam m.enter ⟨"d11",.int,false⟩ (.num ↑n) = .ok (entered m n) := by
    have size : ¬2147483648 ≤ m.blocks.size := by omega
    simp [bindParam,Memory.bind,Memory.reserve,Memory.enter,size]
    rfl
  have found : program.funcs.find? (·.name == seriesDecl.key) =
      some ⟨seriesDecl.key,[⟨"d11",.int,false⟩],.int,.block seriesSite.statements,true⟩ :=
    seriesDecl.found
  have init := RecurrenceActivation.invoke (i := i) (k := k) found (by decide) rfl runtime bind given
  let rest := (seriesSite.statements.drop 3).map Instr.exec ++ tail seriesDecl.key k
  have ordinary : Object.Ordinary rest := phase
  obtain ⟨mid,state,changed,_,_,run⟩ := traverse (vs := vs) (setup runtime nz n) bound
    (by rw [Base.size]; exact room) ordinary
  have effect : Changes m (RecurrenceActivation.done m mid) 3 (fun _ => False) :=
    RecurrenceActivation.frame changed (fun j lt w => Nat.lt_asymm lt (a.lower m w))
  have places := Base.setup (p := program) (a := a) room
    "tests/framework/synthesis/Recurrence.hpp:5:11" "tests/framework/synthesis/Recurrence.hpp:6:11"
    (.exec seriesSite.statement :: rest) vs
  obtain ⟨b,y⟩ := state.locals.y
  refine ⟨_,effect,init.trans (places.trans (run.trans ?_))⟩
  exact (Arguments.ret (eval_read (Eval.var state.locals.sum) y (by simp))).trans
    (close (RecurrenceSeries.valid m n) changed)

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

theorem invocation (γ : GName) (runtime : m.constantFloor = none) (nz : m.blocks.size ≠ 0)
    (bound : n ≤ 50000) (room : m.blocks.size + 3 ≤ 2^31)
    (phase : Object.Ordinary k) (R : Assertion) :
    Invocation γ program seriesDecl.key [.num n] m R k vs
      (fun ex out ev => iprop(⌜ex = .value (.num (answer n)) ∧ ev = [] ∧
        Changes m out 3 (fun _ => False)⌝ ∗ R)) := by
  intro i order stack given
  obtain ⟨out,changed,path⟩ := call (i := i) runtime nz bound room phase given
  refine Rule.lift (out := out) (exit := .value (.num (answer n))) path ?_
  have copy : heap γ m ⊢ heap γ out := heap.transport (fun _ _ present =>
    (changed.same _ (Array.getElem?_eq_some_iff.mp present).choose (fun bad => bad)).trans present)
      (changed.runtime runtime)
  iintro ⟨W,R⟩
  ihave W := copy $$ W
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,changed⟩

end
#print axioms invocation
end Theseus.Tests.InvariantSeries
