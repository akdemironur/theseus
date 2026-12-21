import Theseus.Framework.Automatic.Table
import Theseus.Logic.Slice

/-! Structural descriptions compile a pure model into a list of physical
blocks, a local layout check and a spatial assertion. The user supplies
the meaning of a block and its permissions. Allocation and element keys
for one block belong together. Structural validity alone issues no key. -/
noncomputable section
namespace Theseus.Framework.Structural
open Automatic Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

inductive Shape where
  | unit
  | block (index : Nat) (accept : Block → Prop) (permissions : GName → Assertion)
  | require (condition : Prop) (body : Shape)
  | product (left right : Shape)

namespace Shape

variable {m out : Memory} {j : Nat} {a b c : Shape} {γ : GName}

def support : Shape → List Nat
  | .unit => []
  | .block k _ _ => [k]
  | .require _ d => d.support
  | .product l r => l.support ++ r.support

def Apart (a b : Shape) := ∀ j ∈ a.support, j ∉ b.support

def Valid (m : Memory) : Shape → Prop
  | .unit => True
  | .block k test _ => ∃ v, m.blocks[k]? = some (some v) ∧ test v
  | .require fact d => fact ∧ d.Valid m
  | .product l r => l.Valid m ∧ r.Valid m ∧ l.Apart r

def issued (γ : GName) : Shape → Assertion
  | .unit => iprop(emp)
  | .block _ _ p => p γ
  | .require _ d => d.issued γ
  | .product l r => iprop(l.issued γ ∗ r.issued γ)

theorem Valid.unique (h : a.Valid m) : a.support.Nodup := by
  induction a with
  | unit | block => simp [support]
  | require _ _ ih => exact ih h.2
  | product l r il ir =>
    rw [support,List.nodup_append]
    exact ⟨il h.1,ir h.2.1,fun _ left _ right eq => h.2.2 _ (eq ▸ left) right⟩

theorem Valid.present (h : a.Valid m) (mem : j ∈ a.support) :
    ∃ v, m.blocks[j]? = some (some v) := by
  induction a with
  | unit => cases mem
  | block k test p =>
    obtain ⟨v,hv,_⟩ := h
    have : j = k := List.mem_singleton.mp mem
    exact ⟨v,this.symm ▸ hv⟩
  | require _ _ ih => exact ih h.2 mem
  | product l r il ir =>
    rcases List.mem_append.mp mem with left|right
    · exact il h.1 left
    · exact ir h.2.1 right

theorem Valid.bound (h : a.Valid m) (mem : j ∈ a.support) : j < m.blocks.size := by
  obtain ⟨_,present⟩ := h.present mem
  exact (Array.getElem?_eq_some_iff.mp present).choose

theorem Valid.preserve (h : a.Valid m)
    (same : ∀ j ∈ a.support, out.blocks[j]? = m.blocks[j]?) : a.Valid out := by
  induction a with
  | unit => trivial
  | block k test p =>
    obtain ⟨v,hv,ok⟩ := h
    exact ⟨v,(same k (.head _)).trans hv,ok⟩
  | require _ _ ih => exact ⟨h.1,ih h.2 same⟩
  | product l r il ir =>
    refine ⟨il h.1 ?_,ir h.2.1 ?_,h.2.2⟩
    · exact fun i hi => same i (List.mem_append_left _ hi)
    · exact fun i hi => same i (List.mem_append_right _ hi)

theorem Valid.frame {n : Nat} {W : Nat → Prop} (h : a.Valid m)
    (step : Changes m out n W) (outside : ∀ j ∈ a.support, ¬W j) : a.Valid out :=
  h.preserve fun i hi => step.same i (h.bound hi) (outside i hi)

/-- Physical framing across a local modification. The caller supplies
the checked new layout and nonoverlap at the new support. -/
theorem replace (old : (a.product b).Valid m) (fresh : c.Valid out)
    (kept : ∀ j ∈ b.support, out.blocks[j]? = m.blocks[j]?) (apart : c.Apart b) :
    (c.product b).Valid out := ⟨fresh,old.2.1.preserve kept,apart⟩

theorem separated (h : (a.product b).Valid m) (x : j ∈ a.support) : j ∉ b.support :=
  h.2.2 _ x

theorem split : (a.product b).issued γ ⊣⊢ a.issued γ ∗ b.issued γ := by
  rw [issued]
  constructor <;> iintro H <;> iexact H

/-- The constructor is directional. Only an independently justified
new permission can be reassembled with the reserved sibling. -/
theorem expose (c : Shape) :
    (a.product b).issued γ ⊢ a.issued γ ∗ (c.issued γ -∗ (c.product b).issued γ) := by
  simp only [issued]
  iintro ⟨A,B⟩
  iframe A
  iintro C
  iframe

theorem empty : unit.support = [] ∧ unit.Valid m ∧ unit.issued γ = iprop(emp) :=
  ⟨rfl,trivial,rfl⟩

end Shape

/-- A typed projection can change the public model without changing
the underlying proof obligations. -/
abbrev Description (α : Type) := α → Shape

namespace Description
variable {α β : Type} {m : Memory} {γ : GName}

def project (d : Description α) (f : β → α) : Description β := fun x => d (f x)
def product (a : Description α) (b : Description β) : Description (α × β) :=
  fun x => (a x.1).product (b x.2)
def optional (d : Description α) : Description (Option α)
  | none => .unit
  | some x => d x

theorem absent (d : Description α) : (optional d none).issued γ = iprop(emp) := rfl
theorem present (d : Description α) (x : α) :
    (optional d (some x)).issued γ = (d x).issued γ := rfl

/-- A field owns the member allocation and the current typed cell.
Concrete layout and member path are explicit checks on that block. -/
def field (j g : Nat) (ty : Ty) (phase : Phase) (layout : Block → Prop)
    (value : α → Value) : Description α := fun x =>
  .block j (fun b => layout b ∧ b.storage = .member ∧ b.size = 1 ∧ b.ty = some ty ∧
    b.generation = g ∧ Memory.cellPhase b 0 = phase)
    (fun γ => iprop(owner γ j .member ty 1 ∗ cell γ ⟨j,0⟩ g ty phase (value x)))

/-- Register only after the client supplies its root, activity,
destructor and physical budget. Single-item validity never gives
ambient coverage. -/
structure Registration (d : Description α) where
  id : α → String
  root : α → Nat
  dtor : α → Option String
  cost : α → Nat
  contains : ∀ x, root x ∈ (d x).support
  active : ∀ {m x}, (d x).Valid m → ∃ b, m.blocks[root x]? = some (some b) ∧ b.phase = .live

def table (d : Description α) (reg : Registration d) : Table α where
  id := reg.id
  root := reg.root
  owned x := (d x).support
  dtor := reg.dtor
  resource γ x := (d x).issued γ
  valid m x := (d x).Valid m
  cost := reg.cost
  contains := reg.contains
  active := reg.active
  present h := h.present
  keep h same _ _ := h.preserve same

end Description
end Theseus.Framework.Structural
