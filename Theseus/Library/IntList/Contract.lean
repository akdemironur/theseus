import Theseus.Library.IntList.Action
import Theseus.Library.IntList.Automatic

/-! Public contracts for one implementation shared by independent
clients. The action rule covers all method operands and evaluation orders.
The lifetime rules expose declaration, cleanup and physical retirement. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Construct (p : Program) (V : View) : Prop :=
  ∀ (f : Fresh) γ (i : Info) k vs, f.before.constantFloor = none →
    f.before.blocks[0]? = some none → i.ty = ty → f.bs.size + 3 ≤ 2^31 →
    Rule γ p (.live (.exec (f.stmt i) :: k) vs f.before) f.before iprop(emp)
      k vs (fun e out ev => iprop(
        ⌜e = .fall ∧ ev = [] ∧ Created f out ∧ V.live out f.site []⌝ ∗ V.own γ f.site []))

def Destroy (p : Program) (V : View) : Prop :=
  ∀ γ m s xs k vs, V.live m s xs → m.blocks.size + 2 + xs.length ≤ 2^31 →
    Rule γ p (.live (.destroy dtorName (.loc s.loc) :: k) vs m) m (V.own γ s xs) k vs
      (fun e out ev => iprop(
        ⌜e = .fall ∧ ev = [.entered ⟨s.loc,0,dtorName⟩] ∧ Destroyed s xs m out ∧
          out.blocks[0]? = some none⌝))

structure Spec (p : Program) (V : View) : Prop where
  construct : Construct p V
  invoke : Invoke p V
  destroy : Destroy p V

variable {m out : Memory} {s t : Site} {xs ys : List Node} {action : Action} {j : Nat}

theorem View.bound (V : View) (h : V.live m s xs) (mem : footprint s xs j) :
    j < m.blocks.size := by
  obtain ⟨_,present⟩ := V.present h mem
  exact (Array.getElem?_eq_some_iff.mp present).choose

theorem View.extend (V : View) (h : V.live m s xs)
    (same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : V.live out s xs :=
  V.frame h (fun _ mem => same _ (V.bound h mem))
    ((same _ (Array.getElem?_eq_some_iff.mp (V.guard h)).choose).trans (V.guard h)) rt

theorem View.preserve (V : View) (h : V.live m t ys) (change : Effect m out s xs action)
    (disjoint : ∀ j, footprint t ys j → ¬footprint s xs j)
    (other : ∀ j, footprint t ys j → ¬action.extra j) : V.live out t ys :=
  V.frame h
    (fun j mem => change.same _ (V.bound h mem) (disjoint j mem) (other j mem))
    (change.dead 0 (V.guard h)) (by simpa [Memory.constantFloor,change.scopes] using V.runtime h)

theorem View.separate (V : View) (h : V.live m t ys)
    (disjoint : ∀ j, footprint t ys j → ¬footprint s xs j) (mem : footprint t ys j) :
    ¬footprint s (action.next m xs) j := by
  rintro (site|node)
  · exact disjoint j mem (.inl site)
  · rcases Action.source node with old | fresh
    · exact disjoint j mem (.inr old)
    · exact Nat.not_le_of_lt (V.bound h mem) fresh

end Theseus.Library.IntList
