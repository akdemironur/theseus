import Theseus.Library.RefArray.Public
import Theseus.Logic.IteratorRules

/-! Generic element requirements. RefArray stores references, so the
container needs designation, projection and stability under disjoint
writes. It never copies or destroys a pointee. Permissions for pointees
stay with the client, including when several entries alias. -/
namespace Theseus.Library.RefArray
open Logic Logic.Indexed Logic.Iter

structure Projection (m : Memory) (a : Addr) (via : Option String) (v : Int) : Prop where
  address : m.address (.loc a) = .ok (.ptr a)
  designate : m.designate (.ptr a) = .ok (.loc a)
  read : match via with
    | none => m.load (.loc a) = .ok (.num v)
    | some id => ∃ d, m.member (.loc a) id = .ok (.loc d) ∧ m.load (.loc d) = .ok (.num v)

structure Element (α : Type) where
  name : TypeName
  loc : α → Addr
  value : α → Int
  via : Option String
  footprint : α → Nat → Prop
  live : Memory → α → Prop
  project : ∀ {m x}, live m x → Projection m (loc x) via (value x)
  preserve : ∀ {m out x}, live m x →
    (∀ j, footprint x j → j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live out x

structure Site where
  loc : Addr
  field : Addr
  generation : Nat
  storage : Owner

def Site.addr (s : Site) := s.storage.addr
def Site.base (s : Site) := s.addr 0
def Site.writes (s : Site) (j : Nat) := j = s.storage.block

variable {α : Type} {m out : Memory} {s : Site} {d : Template} {n i : Nat}
  {γ : GName} {E : Element α} {x y : α} {xs ys : List α}

structure Handles (m : Memory) (d : Template) (s : Site) (E : Element α) (xs : List α) : Prop where
  type : d.toTypeName = E.name
  length : xs.length = d.capacity
  valid : ∀ x ∈ xs, E.live m x ∧ ¬ E.footprint x s.storage.block

theorem Handles.project (h : Handles m d s E xs) (atIndex : xs[i]? = some x) :
    Projection m (E.loc x) E.via (E.value x) :=
  E.project (h.valid x (List.mem_of_getElem? atIndex)).1

theorem Handles.preserve (h : Handles m d s E xs)
    (keep : ∀ j, j < m.blocks.size → ¬s.writes j → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Handles out d s E xs := by
  refine ⟨h.type,h.length,?_⟩
  intro x mem
  obtain ⟨live,away⟩ := h.valid x mem
  exact ⟨E.preserve live (fun j inSet lt => keep j lt (fun eq => away (eq ▸ inSet))) rt,away⟩

def ends (x : α) (xs : List α) (y : α) := x :: (xs ++ [y])

theorem Handles.exchange (h : Handles m d s E (ends x xs y)) :
    Handles m d s E (ends y xs x) := by
  refine ⟨h.type,?_,?_⟩
  · simpa [ends] using h.length
  intro z mem
  apply h.valid
  simp [ends] at mem ⊢
  rcases mem with h|h|h
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl h

theorem ends_exists (length : 2 ≤ xs.length) :
    ∃ x mid y, xs = ends x mid y := by
  cases xs with
  | nil => simp at length
  | cons x ys =>
    have ne : ys ≠ [] := by intro e; simp [e] at length
    exact ⟨x,ys.dropLast,ys.getLast ne,by simp [ends,List.dropLast_concat_getLast]⟩

def Element.pointer (E : Element α) (x : α) := Value.ptr (E.loc x)

def Snapshot (m : Memory) (s : Site) (E : Element α) (xs : List α) : Prop :=
  ∀ i x, xs[i]? = some x →
    ∃ b, Slot m (s.addr i) b s.storage.generation s.storage.ty .live (E.pointer x)

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def own (γ : GName) (s : Site) (E : Element α) (xs : List α) :=
  borrow γ ⟨s.storage,0⟩ (xs.map E.pointer)

theorem own.inspect : heap γ m ∗ own γ s E xs ⊢ ⌜Snapshot m s E xs⌝ := by
  refine borrow.slots.trans ?_
  iintro %read
  ipureintro
  intro i x atIndex
  simpa [Site.addr] using read i (E.pointer x) (by simp [atIndex])

end
end Theseus.Library.RefArray
