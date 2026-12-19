import Theseus.Library.Mini.PlanContract

/-! Ownership of a dynamic element and a separately shared failure plan.
Disposal consumes the element, accounts for the destructor's private
storage and reports its identity in the observed event stream. -/
noncomputable section
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure View where
  live : Item → Memory → Prop
  own : GName → Plan → Item → Assertion

structure Disposed (m out : Memory) (q : Plan) (x : Item) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size+1
  receiver : out.blocks[m.blocks.size]? = some none
  released : ∀ j, x.owns j → out.blocks[j]? = some none
  keep : ∀ j, j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?

def deleted (γ : GName) (v : PlanView) (m : Memory) (q : Plan) (x : Item) (b : Budget) :
    Ensures := fun exit out events =>
  iprop(⌜exit = .value .unit ∧ events = [.entered ⟨x.loc,0,trackedDtorName⟩] ∧
    v.live q out ∧ Disposed m out q x⌝ ∗ v.own γ q b.record)

def Delete (p : Program) (t : View) (v : PlanView) : Prop :=
  ∀ {m q x b γ e i k vs}, t.live x m → v.live q m → Budget.Legal b →
    (∀ j, x.owns j → ¬q.owns j) → m.blocks.size+1 ≤ 2^31 → Eval p e m (.ptr x.loc) m →
    Rule γ p (.live (.eval (.deleteObj i false e) :: k) vs m) m
      (iprop(t.own γ q x ∗ v.own γ q b)) k vs (deleted γ v m q x b)

theorem Disposed.expired {m out : Memory} {q : Plan} {x : Item}
    (h : Disposed m out q x) :
    ¬ ∃ b, out.blocks[x.root]? = some (some b) := by
  rintro ⟨_,live⟩
  rw [h.released x.root (by simp [Item.owns])] at live
  cases live

end Theseus.Library.Mini.Tracked
