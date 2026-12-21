import AccumulatorClient
import OwnerLifetime
import Theseus.Framework.InvokeCompose

/-! An open sequential consumer. It accepts arbitrarily many checked
updates and independent scoped subprograms in any order. The final
read observes the then-current value. No provider or C++ declaration
is imported here. -/
noncomputable section
namespace InvokeCases.Sequence
open Theseus Theseus.Framework.Invoke Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
open Accumulator.Client (Names Plan Lifetime Check Local tail ending)
local bi (IProp CppGF)

variable {S : Type} {V : Accumulator.View S} {p : Program} {a : Names}
  {plan : Plan} {initialSlots spent charge slots : Nat} {n z : Int}
  {history expected : Word} {ss : List Stmt} {life : Lifetime p a V plan initialSlots}

def Cursor (life : Lifetime p a V plan initialSlots) (z : Int) (slots : Nat) (expected : Word)
    (spent : Nat) (n : Int) (history : Word) (ss : List Stmt) : Prop :=
  ∀ {γ post m}, Owner.Client.Finish p γ z slots expected post →
    life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Accumulator.Bound n → V.supports m life.site →
    Changes life.installed m spent (V.writes life.site) →
    iprop(heap γ m ∗ V.own γ life.site n ⊢ wp p (.live (paused ss tail) [] m) history post)

theorem start (life : Lifetime p a V plan initialSlots)
    (entry : initial p = .live [.exec (.block (.seq [plan.declare a] :: ss)),
      .endCall "main" .int] [] {})
    (zero : life.installed.blocks[0]? = some none) (rt : life.installed.constantFloor = none)
    (bound : Accumulator.Bound plan.start)
    (rest : Cursor life z slots expected 0 plan.start [] ss) :
    Owner.Client.Complete p z slots expected := by
  intro γ post finish
  rw [entry]
  apply To.wp Arguments.block
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans (heap.transport (m := {}) (out := ({} : Memory).enter)
    (fun _ _ h => h) rfl) ?_
  have init := life.declare γ (paused ss tail) [] (ordinary (fun _ _ => rfl) _) bound
  refine BIBase.Entails.trans ?_ (init.use ?_)
  · iintro H
    iframe
  intro e m ev
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,rfl⟩ := facts
  simp only [resume,List.nil_append]
  iapply rest finish zero rt bound life.live (Changes.refl _ _) $$ [$H $X]

theorem update (t : Check) (ops : Accumulator.Spec p a.advance a.get V)
    (agree : Accumulator.response n = boolean t.accept)
    (room : 1 + initialSlots + spent + 1 ≤ 2^31)
    (rest : Cursor life z slots expected (spent+1) (Accumulator.next n) history ss) :
    Cursor life z slots expected spent n history (t.stmt a plan.id :: ss) := by
  intro γ post m finish zero rt bound live change
  let k := paused ss tail
  apply To.wp (t.enter a plan.id k)
  apply To.wp Arguments.call1
  apply To.wp ((life.binding.preserve change).eval false _ _)
  have ok := t.ordinary a plan.id k (ordinary (fun _ _ => rfl) _)
  refine (ops.advance γ m life.site n _ _ [] live bound ok
    (by rw [change.size,life.slots]; exact room)).use ?_
  intro e out ev
  unfold Accumulator.result
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,bound',live',changed⟩ := facts
  have next := rest finish zero rt bound' live' (change.trans (changed.widen (fun _ h => h.2)))
  have pass := t.pass (p := p) (vs := []) (m := out) a plan.id k
  simp only [resume,List.append_nil,agree]
  iapply pass.wp next $$ [$H $X]

theorem interleave {st : Stmt} {events : Word}
    (run : Scoped p st (1+initialSlots+spent) charge events)
    (stable : ∀ {m out : Memory} {s}, V.supports m s → Changes m out charge (fun _ => False) →
      V.supports out s)
    (room : 1 + initialSlots + spent + charge ≤ 2^31)
    (rest : Cursor life z slots expected (spent+charge) n (history ++ events) ss) :
    Cursor life z slots expected spent n history (st :: ss) := by
  intro γ post m finish zero rt bound live change
  refine run.resume (k := paused ss tail) (by rw [change.size,life.slots])
    (change.dead _ zero) (change.runtime rt) (ordinary (fun _ _ => rfl) _) room ?_
  intro out inner
  exact rest finish zero rt bound (stable live inner)
    (change.trans (inner.widen (fun _ bad => bad.elim)))

theorem observe (ops : Accumulator.Spec p a.advance a.get V)
    (answer : n = z) (count : 1 + initialSlots + spent + 1 = slots)
    (trace : history = expected) (room : slots ≤ 2^31) :
    Cursor life z slots expected spent n history
      [.ret (some (Accumulator.Client.getCall a plan.id plan.getLoc))] := by
  subst z slots expected
  intro γ post m finish _ _ bound live change
  have read := Accumulator.Client.consume (γ := γ) (n := n) (k := tail) (vs := []) (ts := [])
    (pos := plan.getLoc) ops (life.binding.preserve change) live bound trivial (fun _ _ => rfl)
    (by rw [change.size,life.slots]; exact room)
  refine read.use ?_
  intro e out ev
  simp only [Accumulator.Client.result,Accumulator.Client.answer]
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,ok,alive,effect⟩ := facts
  have total := change.trans effect.total
  have ret : To p (.live (.jump .ret :: tail) [.num n] out)
      (.live (.leave :: ending) [.num n] out) := Segment.one rfl rfl
  have close := life.leave γ ending [.num n] out n _ (fun _ _ => rfl) ok alive total
  have cleanup : heap γ out ∗ V.own γ life.site n ⊢
      wp p (.live (.leave :: ending) [.num n] out) history post := by
    refine close.use ?_
    intro e final word
    iintro ⟨H,%facts⟩
    obtain ⟨rfl,rfl,scopes,size,empty⟩ := facts
    simp only [resume,List.append_nil]
    have done := finish final scopes (by rw [size,total.size,life.slots]; rfl) empty
    unfold Owner.Client.ending at done
    unfold ending
    iapply done $$ H
  simp only [resume,List.append_nil]
  iapply ret.wp cleanup $$ [$H $X]

end InvokeCases.Sequence
