import PropagationCases
import RecurrenceSeries

/-! Supply the quadratic component separately via the checked recurrence.
The affine component and the terminal overshoot come from the selected arm. -/
namespace Theseus.Tests.PropagationSeries
open Framework Framework.VC Framework.Propagation Logic Logic.Indexed
open RecurrenceSource RecurrenceCases RecurrenceSeries PropagationCases

variable {m : Memory} {e : Env} {n : Nat} {a : Index} {k : Code} {vs : Stack}
  {arm : Method}

def view (n : Nat) (a : Index) : Point := ⟨n,a.value.x.toNat,a.time,0⟩

structure Valid (arm : Method) (n : Nat) (a : Index) : Prop where
  low : 0 ≤ a.value.x
  linear : holds (proposal .series arm).facts (view n a)
  sum : a.value.y = 3 * (a.time : Int) * a.time - 2 * a.time

def propagated (arm : Method) (e : Env) (n : Nat) (m : Memory) : Plan Index Int :=
  {plan e n m with valid := fun a _ => Valid arm n a, rank := fun a => rank (view n a)}

theorem recover (h : Valid arm n a) :
    series.pair.Closed RecurrenceCases.zero a.time a.value := by
  have x : a.value.x.toNat = 2*a.time := ((PropagationCases.checked .series arm).read h.linear).stride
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
  have step := (PropagationCases.checked .series arm).step h.linear active
  rw [link] at step
  exact ⟨⟨by change 0 ≤ b.value.x; omega,step.1,(seriesFormula
    (series.pair.preserve (recover h))).2⟩,step.2⟩

theorem finish (h : Valid arm n a) (stop : ¬a.value.x < (n : Int)) :
    a.value = ⟨2*(total n : Int),answer n⟩ := by
  have ok := PropagationCases.checked .series arm
  have done : Propagation.allowed (profile .series) (view n a) .exhausted := by
    change n ≤ a.value.x.toNat; omega
  have upper : a.value.x.toNat < n + 2 := (ok.stop h.linear done).2.1
  have x : a.value.x.toNat = 2*a.time := (ok.read h.linear).stride
  have eq : a.time = total n := by unfold total; omega
  have count : a.value.x = 2*(total n : Int) := by omega
  have ans : a.value.y = answer n := by unfold answer; rw [← eq]; exact h.sum
  rw [← count,← ans]

theorem traverse (arm : Method) (state : StateAt e n RecurrenceCases.zero m) (bound : n ≤ 50000)
    (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal program seriesSite.statement m k vs (answer n) 0
      (fun y out => StateAt e n ⟨2*(total n : Int),y⟩ out)
      (fun _ out => Changes m out 0 e.vars.writes) := by
  refine Plan.run (test := series.guard) (step := .block series.pair.code)
    seriesSite (propagated arm e n m) ⟨0,RecurrenceCases.zero⟩ rfl phase
    ⟨Int.le_refl _,(PropagationCases.checked .series arm).init n,rfl⟩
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

#print axioms traverse
end Theseus.Tests.PropagationSeries
