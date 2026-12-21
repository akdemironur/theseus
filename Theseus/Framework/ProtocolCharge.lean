import Theseus.Framework.ProtocolIdentity
import Theseus.Library.Concurrent.Adequacy

/-! Price an operation once, on its actual release. A waiting caller
    still reserves the model maximum. A returned caller pays nothing
    further. The bill can be sharper than the reservation. -/
noncomputable section
namespace Theseus.Framework.Protocol
open Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A} {d : Model O A X}
    {r : Resources X} {rate : O → Nat} {h : Log O A} {x : X} {ws : Workers O A}
    {t : Bool} {op : O} {a : A}

/-- The method proof supplies the exact price. The published launch
    interface only requires the upper bound for every eligible method. -/
def Priced (p : Program) (c : Interface O A) (d : Model O A X) (r : Resources X)
    (rate : O → Nat) : Prop :=
  ∀ γ m x t op old, d.eligible op → m.blocks.size + d.cost ≤ 2^31 →
    let result := d.apply t op old x
    iprop(heap γ m ∗ r.shared γ x m ∗ r.localOwn γ t old ⊢ |==> (∃ v out,
      ⌜To p (c.enter t op m) (.live [] [v] out) ∧
        c.observe t op v out = some result.1 ∧ out.blocks.size = m.blocks.size + rate op⌝ ∗
      heap γ out ∗ r.shared γ result.2 out ∗ r.localOwn γ t result.1.2))

theorem Priced.implements {f : Interface O A} (exact : Priced p f d r rate)
    (bound : ∀ o, d.eligible o → rate o ≤ d.cost) : Implements p f d r := by
  intro γ m x t op old valid room
  iintro H
  imod exact γ m x t op old valid room $$ H with ⟨%v,%out,%facts,H⟩
  imodintro
  iexists v,out
  iframe
  ipureintro
  exact ⟨facts.1,facts.2.1,by rw [facts.2.2]; exact Nat.add_le_add_left (bound op valid) _⟩

def debit (rate : O → Nat) (ws : Workers O A) : Event O A → Nat
  | .commit t _ _ => match (ws t).pc with
    | .wait op => rate op
    | _ => 0
  | _ => 0

def charge (d : Model O A X) (rate : O → Nat)
    (u : Boundary O A X × Nat) (e : Event O A) :=
  (advance d u.1 e,u.2 + debit rate u.1.workers e)

def bill (c : Library.Concurrent.Source O A) (d : Model O A X) (rate : O → Nat) (h : Log O A) :=
  (h.foldl (charge d rate) (start c d,0)).2

theorem project :
    (h.foldl (charge d rate) (start c d,0)).1 = replay c d h := by
  suffices ∀ (u : Boundary O A X × Nat),
      (h.foldl (charge d rate) u).1 = h.foldl (advance d) u.1 from this _
  induction h with
  | nil => intro u; rfl
  | cons e h ih => intro u; exact ih _

theorem bill_cons (tr : Trace c d ws h x) (e : Event O A) :
    bill c d rate (h ++ [e]) = bill c d rate h + debit rate ws e := by
  simp only [bill,List.foldl_append,List.foldl_cons,List.foldl_nil,charge,project,(agree tr).workers]

theorem bill_commit (tr : Trace c d ws h x) (pc : (ws t).pc = .wait op) :
    bill c d rate (h ++ [.commit t (ws t).seq a]) = bill c d rate h + rate op := by
  rw [bill_cons tr]
  simp [debit,pc]

structure Ledger (c : Library.Concurrent.Source O A) (d : Model O A X)
    (ws : Workers O A) (h : Log O A) (x : X) : Prop where
  trace : Trace c d ws h x
  counts : Counters.Equations c ws h
  agreement : Agreement c d ws h x
  keys : Correct (replay c d h)

theorem issue (tr : Trace c d ws h x) : Ledger c d ws h x :=
  ⟨tr,Counters.infer tr,agree tr,track tr⟩

end Theseus.Framework.Protocol
