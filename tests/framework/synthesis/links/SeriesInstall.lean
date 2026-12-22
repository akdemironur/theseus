import SeriesPublic
import SeriesStep

/-! The arithmetic proof of the quadratic relation is independent of
    the order and footprint certificate supplied at installation. -/
noncomputable section
namespace Theseus.Tests.InferSeries
open Framework Framework.VC Framework.Propagation Logic Logic.Indexed
open RecurrenceSource RecurrenceCases RecurrenceSeries PropagationCases
open Templates Templates.Series

structure Ledger where
  valid : Env → Nat → Memory → Memory → Prop
  start : ∀ {e m}, valid e 0 m m
  next : ∀ {e i m u x out}, valid e i m u → Tick e x u out → valid e (i+1) m out
  finish : ∀ {e i m out}, valid e i m out → Changes m out 0 e.vars.writes

variable {m : Memory} {e : Env} {n : Nat} {k : Code} {vs : Stack} {p : Program}

def annotated (arm : Facts .series) (log : Ledger) (e : Env) (n : Nat) (m : Memory) :=
  { propagated arm e n m with
    footprint := fun a u => StateAt e n a.value u ∧ log.valid e a.time m u
    move := fun a u _ b w => b = Index.mk (a.time+1) (series.pair.step a.value) ∧
      StateAt e n b.value w ∧ Tick e a.value.x u w }

theorem walk (link : Header.Linked program p) (arm : Facts .series) (log : Ledger)
    (state : StateAt e n RecurrenceCases.zero m) (bound : n ≤ 50000)
    (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal p seriesSite.statement m k vs (answer n) 0
      (fun y out => StateAt e n ⟨2*(total n : Int),y⟩ out)
      (fun _ out => log.valid e (total n) m out) := by
  refine Plan.run (test := series.guard) (step := .block series.pair.code)
    (seriesSite.link link) (annotated arm log e n m) ⟨0,RecurrenceCases.zero⟩ rfl phase
    ⟨Int.le_refl _,arm.init n,rfl⟩
    ⟨state,log.start⟩ rfl rfl room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u ok
    exact ⟨_,_,⟨rfl,rfl⟩,checkGuard ok.owns.1⟩
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    have more := of_decide_eq_true test.symm
    have inv := recover ok.holds
    have eq := (seriesFormula inv).1
    obtain ⟨w,run,current,step⟩ := stepAt (p := p) ok.owns.1 (seriesSafe inv (by omega))
    exact ⟨_,w,run,rfl,current,step⟩
  · intro a u v b w h
    obtain ⟨rfl,_⟩ := h.change
    exact (advance h.holds (of_decide_eq_true h.checked.1.symm)).1
  · intro a u v b w h
    obtain ⟨rfl,current,step⟩ := h.change
    exact ⟨current,log.next h.owns.2 step⟩
  · intro a u v b w h
    obtain ⟨rfl,_⟩ := h.change
    exact (advance h.holds (of_decide_eq_true h.checked.1.symm)).2
  · intro _ _ _ _ _ h
    exact h.change.2.2.changes.size
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    exact Templates.Series.finish ok.holds (of_decide_eq_false test.symm) ▸ ok.owns.1
  · intro a u v ok
    obtain ⟨test,rfl⟩ := ok.checked
    have count : a.value.x = 2 * (total n : Int) :=
      congrArg Recurrence.Point.x (Templates.Series.finish ok.holds (of_decide_eq_false test.symm))
    have position := (seriesFormula (recover ok.holds)).1
    have eq : a.time = total n := by omega
    exact eq ▸ ok.owns.2
  · intro _ _ _ h
    exact congrArg (fun u : Memory => u.blocks.size) h.checked.2

open Library RecurrenceActivation

theorem call (link : Header.Linked program p) (arm : Facts .series) (log : Ledger)
    {i : Info} {order : List Nat} {args : Stack}
    (runtime : m.constantFloor = none) (nz : m.blocks.size ≠ 0)
    (bound : n ≤ 50000) (room : m.blocks.size + 3 ≤ 2^31)
    (phase : Object.Ordinary k) (given : gather order args = ([.num n],vs)) :
    ∃ mid, Changes m (done m mid) 3 (fun _ => False) ∧
      log.valid (activation m n) (total n) ((callBase m n).entry m) mid ∧
      To p (.live (.invoke i seriesDecl.key order :: k) args m)
        (.live k (.num (answer n) :: vs) (done m mid)) := by
  let a := callBase m n
  have bind : bindParam m.enter ⟨"d11",.int,false⟩ (.num ↑n) = .ok (entered m n) := by
    have size : ¬2147483648 ≤ m.blocks.size := by omega
    simp [bindParam,Memory.bind,Memory.reserve,Memory.enter,size]
    rfl
  have found : p.funcs.find? (·.name == seriesDecl.key) =
      some ⟨seriesDecl.key,[⟨"d11",.int,false⟩],.int,.block seriesSite.statements,true⟩ :=
    link.function seriesDecl.found
  have init := RecurrenceActivation.invoke (i := i) (k := k) found (by decide) rfl runtime bind given
  let rest := (seriesSite.statements.drop 3).map Instr.exec ++ tail seriesDecl.key k
  have ordinary : Object.Ordinary rest := phase
  obtain ⟨mid,state,history,_,_,run⟩ := walk (vs := vs) link arm log (setup runtime nz n) bound
    (by rw [Base.size]; exact room) ordinary
  have changed := log.finish history
  have effect : Changes m (done m mid) 3 (fun _ => False) :=
    RecurrenceActivation.frame changed (fun j lt w => Nat.lt_asymm lt (a.lower m w))
  have places := Base.setup (p := p) (a := a) room
    "tests/framework/synthesis/Recurrence.hpp:5:11" "tests/framework/synthesis/Recurrence.hpp:6:11"
    (.exec seriesSite.statement :: rest) vs
  obtain ⟨b,y⟩ := state.locals.y
  refine ⟨mid,effect,history,init.trans (places.trans (run.trans ?_))⟩
  exact (Arguments.ret (eval_read (Eval.var state.locals.sum) y (by simp))).trans
    (close (RecurrenceSeries.valid m n) changed)

open Iris Iris.BI
local bi (IProp CppGF)

def Linked := ∀ {p : Program}, Header.Linked program p → SeriesClient.Spec p seriesDecl.key

theorem install (log : Ledger) (arm : Facts .series) : Linked := by
  intro p link m n k vs γ runtime nz bound room phase R i order stack given
  obtain ⟨mid,changed,_,path⟩ := call (i := i) link arm log runtime nz bound room phase given
  refine Rule.lift (out := done m mid) (exit := .value (.num (answer n))) path ?_
  have copy : heap γ m ⊢ heap γ (done m mid) := heap.transport (fun _ _ present =>
    (changed.same _ (Array.getElem?_eq_some_iff.mp present).choose (fun bad => bad)).trans present)
      (changed.runtime runtime)
  iintro ⟨W,R⟩
  ihave W := copy $$ W
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,changed⟩

#print axioms walk
#print axioms install
end Theseus.Tests.InferSeries
