import RecurrenceSeries
import RecurrenceActivation
import Theseus.Logic.Invocation
import Theseus.Logic.IndexedLifetime

/-! Series uses a by-value argument. Its input and two locals are the
only slots allocated over the entire invocation, even for an empty loop. -/
namespace Theseus.Tests.RecurrenceSeries
open Framework Framework.Recurrence Logic Logic.Indexed Library RecurrenceActivation
open RecurrenceCases RecurrenceSource

variable {m : Memory} {n : Nat} {i : Info} {order : List Nat}
  {k : Code} {args vs : Stack}

def parameter (n : Nat) : Block :=
  {storage := .auto,ty := some .int,size := 1,fill := .uninit,
    cells := Std.TreeMap.ofList [(0,Value.num ↑n)]}

def callBase (m : Memory) (n : Nat) : Base :=
  ⟨parameter n,{}, {names := [("d11",PointerLocal.addr m)],owned := [m.blocks.size]},
    series.pair.x,series.pair.y⟩

def entered (m : Memory) (n : Nat) : Memory :=
  ⟨m.blocks.push (some (parameter n)),(callBase m n).paramScope :: m.scopes⟩

theorem valid (m : Memory) (n : Nat) : RecurrenceActivation.Valid (callBase m n) m :=
  ⟨⟨.int,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,.inr ⟨rfl,rfl⟩⟩

def activation (m : Memory) (n : Nat) : Env :=
  ⟨(callBase m n).locals m,PointerLocal.addr m,0,fun w =>
    Nat.lt_irrefl _ ((callBase m n).lower m w)⟩

theorem setup (rt : m.constantFloor = none) (nz : m.blocks.size ≠ 0) (n : Nat) :
    StateAt (activation m n) n RecurrenceCases.zero ((callBase m n).entry m) := by
  let a := callBase m n
  have runtime : (a.entry m).constantFloor = none := rt
  exact ⟨Base.live (a := a) (m := m) runtime rfl rfl,rfl,parameter n,
    nz,a.one m,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime⟩

theorem call (runtime : m.constantFloor = none) (nz : m.blocks.size ≠ 0)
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
  let pos := "tests/framework/synthesis/Recurrence.hpp:5:11"
  let pos' := "tests/framework/synthesis/Recurrence.hpp:6:11"
  have places := Base.setup (p := program) (a := a) room pos pos'
    (.exec seriesSite.statement :: rest) vs
  obtain ⟨b,y⟩ := state.locals.y
  refine ⟨_,effect,init.trans (places.trans (run.trans ?_))⟩
  exact (Arguments.ret (eval_read (Eval.var state.locals.sum) y (by simp))).trans
    (close (valid m n) changed)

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
end Theseus.Tests.RecurrenceSeries
