import Theseus.Applications.ChainCallerPop
import Theseus.Framework.Automatic.Finish

noncomputable section
namespace Theseus.Applications.Lists
open Logic Logic.Indexed Library Library.IntList Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {p : Program} {m mid out : Memory} {s : Site} {xs : List Node}
  {n j z : Nat} {x y old : Int} {i l o t : Info} {id arg pos : String} {e : Expr}
  {γ : GName} {rest : List Scope} {k : Code} {vs : Stack} {us ws rs : List Binding}

def readAt (i l : Info) (id : String) :=
  Expr.cast i "LValueToRValue" (.var l id)

theorem access (cut : Focus id (.output id j x) (.output id j x) us rs rs us)
    (ok : Frame (table V).book us rest n m) :
    heap γ m ∗ (table V).book.resources γ us ⊢
      ⌜Eval p (readAt i l id) m (.num x) m ∧ Eval p (readAt i l id) m.enter (.num x) m.enter⌝ := by
  have take := Table.perm (T := table V) (γ := γ) cut.before
  have original : m.lookup id = .ok (.loc ⟨j,0⟩) := Table.accessed ok cut
  have inner : m.enter.lookup id = .ok (.loc ⟨j,0⟩) := by
    simpa [Memory.enter,Memory.lookup,List.findSome?,List.lookup] using original
  have part : (table V).bundle γ us ⊢
      (owner γ j .auto .int 1 ∗ integer γ ⟨j,0⟩ 0 x) ∗ (table V).bundle γ rs := take
  change iprop(heap γ m ∗ (table V).packed γ us ⊢ _)
  iintro ⟨W,H⟩
  ihave ⟨-,B⟩ := Table.unpack $$ H
  ihave ⟨⟨-,X⟩,-⟩ := part $$ B
  ihave %fact := Indexed.agreement $$ [$W $X]
  obtain ⟨b,slot⟩ := fact
  ipureintro
  exact ⟨eval_read (Eval.var original) slot (by intro eq; cases eq),
    eval_read (Eval.var inner) (slot.transport rfl (by exact slot.runtime)) (by intro eq; cases eq)⟩

theorem read (_ : Spec p V)
    (cut : Focus id (.output id j x) (.output id j x) us rs rs us) :
    Expression (table V).book p us n (readAt i l id) (.num x) us 0 := by
  intro m rest γ k vs ok _
  apply Rule.inspect (access (γ := γ) (p := p) (i := i) (l := l) cut ok)
  intro proof
  refine Rule.lift (out := m) (exit := .value (.num x)) (proof.1 k vs) ?_
  unfold result
  iintro ⟨W,A⟩
  imodintro
  iframe W A
  ipureintro
  exact ⟨rfl,rfl,ok⟩

theorem early (_ : Spec p V)
    (cut : Focus id (.output id j x) (.output id j x) us rs rs us) :
    Local (table V).book p us n (readAt i l id) x := by
  intro m rest γ ok
  iintro H
  ihave %proof := access (p := p) (i := i) (l := l) cut ok $$ H
  ipureintro
  exact proof.2

end Theseus.Applications.Lists
