import Theseus.Library.RefArray.Model
import Theseus.Logic.RegionExchange

/-! The two endpoint permissions are obtained by splitting one ordered
borrow. Rewriting them changes only the order, even if the endpoints
designate the same object. -/
noncomputable section
namespace Theseus.Library.RefArray
open Logic Logic.Indexed Logic.Iter Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {E : Element α} {x y : α} {xs : List α}
  {m : Memory} {s : Site} {b : Block} {γ : GName} {i : Nat}

def Cell (m : Memory) (s : Site) (E : Element α) (b : Block) (i : Nat) (x : α) :=
  Slot m (s.addr i) b s.storage.generation s.storage.ty .live (E.pointer x)

structure Endpoints (m : Memory) (s : Site) (E : Element α) (b : Block) (i : Nat) (x y : α) :
    Prop where
  first : Cell m s E b 0 x
  last : Cell m s E b i y
  positive : 0 < i

def swapped (m : Memory) (s : Site) (E : Element α) (b : Block) (i : Nat) (x y : α) :=
  region.swapped m s.base (s.addr i) b (E.pointer x) (E.pointer y)

theorem Endpoints.different (h : Endpoints m s E b i x y) : s.base ≠ s.addr i := by
  simp [Site.addr,Site.base,Owner.addr,Nat.ne_of_lt h.positive]

theorem Endpoints.effect (h : Endpoints m s E b i x y) :
    Changes m (swapped m s E b i x y) 0 s.writes :=
  region.changes h.first h.last rfl h.different rfl

theorem Snapshot.endpoints (h : Snapshot m s E (ends x xs y)) :
    ∃ b, Endpoints m s E b (xs.length+1) x y := by
  obtain ⟨b,left⟩ := h 0 x rfl
  obtain ⟨c,right⟩ := h (xs.length+1) y (by simp [ends])
  cases Option.some.inj (Option.some.inj (right.present.symm.trans left.present))
  exact ⟨_,left,right,by omega⟩

theorem own.exchange (h : Endpoints m s E b (xs.length+1) x y) :
    heap γ m ∗ own γ s E (ends x xs y) ⊢ |==>
      (heap γ (swapped m s E b (xs.length+1) x y) ∗ own γ s E (ends y xs x)) := by
  have l : ((ends x xs y).map E.pointer)[0]? = some (E.pointer x) := rfl
  have r : ((ends x xs y).map E.pointer)[xs.length+1]? = some (E.pointer y) := by
    simp [ends]
  have update := region.exchange (γ := γ) (a := s.base) (m := m) (t := s.storage.ty)
    (g := s.storage.generation) (b := b) l r (by omega) h.first
    (by simpa [Cell,Site.base,Site.addr,advance,Owner.addr] using h.last)
  have eq : (((ends x xs y).map E.pointer).set 0 (E.pointer y)).set
      (xs.length+1) (E.pointer x) = (ends y xs x).map E.pointer := by
    simp [ends]
  rw [eq] at update
  simpa [own,borrow,Position.addr,swapped,Site.base,Site.addr,Owner.addr,advance] using update

end Theseus.Library.RefArray
