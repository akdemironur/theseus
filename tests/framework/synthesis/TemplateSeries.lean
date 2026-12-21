import TemplateFacts
import RecurrenceSeriesCall

/-! Parameterize the physical obligations of PropagationSeries by the numeric
    relation and its checked interface. Both routes use the same local effects. -/
namespace Theseus.Tests.Templates.Series
open Framework Framework.VC Framework.Propagation Logic Logic.Indexed
open RecurrenceSource RecurrenceCases RecurrenceSeries PropagationCases

variable {m : Memory} {e : Env} {n : Nat} {a : Index} {k : Code} {vs : Stack}
  {arm : Facts .series}

def view (n : Nat) (a : Index) : Point := ⟨n,a.value.x.toNat,a.time,0⟩

structure Valid (arm : Facts .series) (n : Nat) (a : Index) : Prop where
  low : 0 ≤ a.value.x
  linear : arm.valid (view n a)
  sum : a.value.y = 3 * (a.time : Int) * a.time - 2 * a.time

def propagated (arm : Facts .series) (e : Env) (n : Nat) (m : Memory) : Plan Index Int :=
  {plan e n m with valid := fun a _ => Valid arm n a, rank := fun a => rank (view n a)}

theorem recover (h : Valid arm n a) :
    series.pair.Closed RecurrenceCases.zero a.time a.value := by
  have x : a.value.x.toNat = 2*a.time := (arm.read h.linear).stride
  have low := h.low
  have sum := h.sum
  refine ⟨by change a.value.x = 0 + 2*a.time; omega,?_⟩
  change 2*(a.value.y-0) = 2*(a.time:Int)*(3*0+1) + 3*2*a.time*((a.time:Int)-1)
  grind

theorem advance (h : Valid arm n a) (go : a.value.x < (n : Int)) :
    let b : Index := ⟨a.time+1,series.pair.step a.value⟩
    Valid arm n b ∧ rank (view n b) < rank (view n a) := by
  let b : Index := ⟨a.time+1,series.pair.step a.value⟩
  have low := h.low
  have eq : b.value.x = a.value.x + 2 := rfl
  have active : Propagation.allowed (profile .series) (view n a) .back := by
    change a.value.x.toNat < n
    omega
  have link : move (profile .series) (view n a) = view n b := by
    have x : a.value.x.toNat + 2 = b.value.x.toNat := by omega
    exact congrArg (fun i => Point.mk n i (a.time+1) 0) x
  have step := arm.step h.linear active
  rw [link] at step
  exact ⟨⟨by change 0 ≤ b.value.x; omega,step.1,(seriesFormula
    (series.pair.preserve (recover h))).2⟩,step.2⟩

theorem finish (h : Valid arm n a) (stop : ¬a.value.x < (n : Int)) :
    a.value = ⟨2*(total n : Int),answer n⟩ := by
  have done : Propagation.allowed (profile .series) (view n a) .exhausted := by
    change n ≤ a.value.x.toNat; omega
  have upper : a.value.x.toNat < n + 2 := (arm.stop h.linear done).2.1
  have x : a.value.x.toNat = 2*a.time := (arm.read h.linear).stride
  have eq : a.time = total n := by unfold total; omega
  have count : a.value.x = 2*(total n : Int) := by omega
  have ans : a.value.y = answer n := by unfold answer; rw [← eq]; exact h.sum
  rw [← count,← ans]

theorem traverse (arm : Facts .series) (state : StateAt e n RecurrenceCases.zero m) (bound : n ≤ 50000)
    (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal program seriesSite.statement m k vs (answer n) 0
      (fun y out => StateAt e n ⟨2*(total n : Int),y⟩ out)
      (fun _ out => Changes m out 0 e.vars.writes) := by
  refine Plan.run (test := series.guard) (step := .block series.pair.code)
    seriesSite (propagated arm e n m) ⟨0,RecurrenceCases.zero⟩ rfl phase
    ⟨Int.le_refl _,arm.init n,rfl⟩
    ⟨state,Changes.refl _ _⟩ rfl rfl room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u ok
    exact ⟨_,_,⟨rfl,rfl⟩,guard ok.owns.1⟩
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    have more := of_decide_eq_true test.symm
    have inv := recover ok.holds
    have eq := (seriesFormula inv).1
    obtain ⟨w,run,current,step⟩ := body ok.owns.1 inv (by omega)
    exact ⟨_,w,run,rfl,current,step⟩
  · intro a u v b w h
    obtain ⟨rfl,_⟩ := h.change
    exact (advance h.holds (of_decide_eq_true h.checked.1.symm)).1
  · intro a u v b w h
    exact ⟨h.change.2.1,h.owns.2.trans h.change.2.2⟩
  · intro a u v b w h
    obtain ⟨rfl,_⟩ := h.change
    exact (advance h.holds (of_decide_eq_true h.checked.1.symm)).2
  · intro _ _ _ _ _ h
    exact h.change.2.2.size
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    exact finish ok.holds (of_decide_eq_false test.symm) ▸ ok.owns.1
  · intro _ _ _ h
    exact h.checked.2.symm ▸ h.owns.2
  · intro _ _ _ h
    exact congrArg (fun u : Memory => u.blocks.size) h.checked.2

open Library RecurrenceActivation

theorem call (arm : Facts .series) {i : Info} {order : List Nat} {args : Stack}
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
  obtain ⟨mid,state,changed,_,_,run⟩ := traverse (vs := vs) arm (setup runtime nz n) bound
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

def Goal : Prop := ∀ {m : Memory} {n : Nat} {k : Code} {vs : Stack}
    (γ : GName) (_runtime : m.constantFloor = none) (_nz : m.blocks.size ≠ 0)
    (_bound : n ≤ 50000) (_room : m.blocks.size + 3 ≤ 2^31)
    (_phase : Object.Ordinary k) (R : Assertion),
    Invocation γ program seriesDecl.key [.num n] m R k vs
      (fun ex out ev => iprop(⌜ex = .value (.num (answer n)) ∧ ev = [] ∧
        Changes m out 3 (fun _ => False)⌝ ∗ R))

theorem invocation (arm : Facts .series) : Goal := by
  intro m n k vs γ runtime nz bound room phase R
  intro i order stack given
  obtain ⟨out,changed,path⟩ := call (i := i) arm runtime nz bound room phase given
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

theorem template : Goal := invocation (direct _)
theorem automatic (mode : Propagation.Method) : Goal := invocation (inferred _ mode)

#print axioms template
#print axioms automatic
end Theseus.Tests.Templates.Series
