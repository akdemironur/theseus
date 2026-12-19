import Theseus.Library.Mini.Site
import Theseus.Logic.IndexedMethod

/-! Public observer interface. Borrows are interpreted against the
current state. The caller can retain a pointer value across a call, but
must establish that its identity is still live to read the member. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def valueId := "d5"

structure Projection (m : Memory) (x : Item) : Prop where
  address : m.address (.loc x.loc) = .ok (.ptr x.loc)
  designate : m.designate (.ptr x.loc) = .ok (.loc x.loc)
  member : ∃ d, m.member (.loc x.loc) valueId = .ok (.loc d) ∧
    m.load (.loc d) = .ok (.num x.value)

structure View where
  live : Site → State → Memory → Prop
  own : GName → Site → State → Assertion
  legal : ∀ {s q m}, live s q m → q.Legal
  runtime : ∀ {s q m}, live s q m → m.constantFloor = none
  address : ∀ {s q m}, live s q m → m.address (.loc s.loc) = .ok (.ptr s.loc)
  extend : ∀ {s q m out}, live s q m →
    (∀ j, j < m.blocks.size → q.owns s j ∨ q.plan.owns j → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live s q out
  inspect : ∀ {s q m γ i x}, live s q m → q.Borrow i x → heap γ m ∗ own γ s q ⊢ ⌜Projection m x⌝

def View.atState (v : View) (s : Site) (q : State) : Indexed.View Unit :=
  ⟨s.loc,v.live s q,fun γ _ => v.own γ s q,v.address⟩

def Getter (p : Program) (v : View) (s : Site) (q : State) (fn : String)
    (args : Stack) (value : Value) (cost : Nat) : Prop :=
  ∀ X, Indexed.Method p fn (v.atState s q) args () () value cost (fun _ => False) X X

structure Observers (p : Program) (v : View) : Prop where
  size : ∀ {s q}, Getter p v s q sizeName [] (.num q.size) 1
  capacity : ∀ {s q}, Getter p v s q capacityName [] (.num q.cap) 1
  access : ∀ {s q} {i : Nat} {x}, q.Borrow i x → Getter p v s q atName [.num i] (.loc x.loc) 2

end Theseus.Library.Mini
