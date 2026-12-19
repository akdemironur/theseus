import LagFresh
import DynamicModel
import Library

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

private def onlyField (p : Program) : Except (List String) Param := do
  let selected ← layout p shape.name
  let [f] := selected.record.fields | throw ["expected a single Echo field"]
  return f

def pendingField := cpp_select% (onlyField library)
def query := cpp_select% (definition library waiting.name)
def action := cpp_select% (definition library record.name)
def final := cpp_select% (definition library shape.dtor)

abbrev Item := Class.Object Model

def site (a : Item) : Site := ⟨shape.name,a.id,pendingField.id,a.root,a.root+1⟩
def point (a : Item) : Option Nat := a.model.map Prod.fst
def ptr (a : Item) : Value := .ptr (baseAddress (point a))
def elem (a : Item) : Block := member a.root 0 (.ptr .int) (ptr a)

structure Ready (m : Memory) (a : Item) : Prop where
  live : ScalarMember.Live m (site a) (.ptr .int) (ptr a)
  zero : m.blocks[0]? = some none
  payload : ∀ j x, a.model = some (j,x) →
    j ≠ 0 ∧ m.blocks[j]? = some (some (Fresh.scalar x))

def permissions (a : Item) : Batch :=
  (ownerKey a.root,.owner .auto (.record shape.name) 1) ::
  (ownerKey (a.root+1),.owner .member (.ptr .int) 1) ::
  (cellKey (site a).field,.cell 0 (.ptr .int) .live (ptr a)) ::
  match a.model with
  | none => []
  | some (j,x) => [(ownerKey j,.owner (.dynamic false) .int 1),
                     (cellKey ⟨j,0⟩,.cell 0 .int .live (.num x))]

variable {m out : Memory} {a : Item} {j : Nat}

theorem inside : j ∈ shape.owned a ↔ ScalarMember.owns (site a) j ∨ point a = some j := by
  change j ∈ a.root :: (a.root + 1) :: (point a).toList ↔ (j = a.root ∨ j = a.root+1) ∨ _
  simp [or_assoc]

theorem node (eq : point a = some j) : ∃ x, a.model = some (j,x) := by
  obtain ⟨⟨_,x⟩,given,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨x,given⟩

namespace Ready
theorem runtime (h : Ready m a) : m.constantFloor = none := h.live.cell.runtime

theorem access (h : Ready m a) : MemberSlot m (site a).loc (site a).field shape.name pendingField.id
    ((site a).header .live) (elem a) 0 (.ptr .int) (ptr a) :=
  ⟨⟨h.live.root,h.live.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.runtime⟩,
   ⟨⟨pendingField.id,false,some (site a).field,0⟩,by simp [Site.header,site],rfl⟩,h.live.cell⟩

theorem lease (h : Ready m a) : Disposable m false .int 1 (point a) := by
  intro j eq
  obtain ⟨x,hx⟩ := node eq
  obtain ⟨nz,entry⟩ := h.payload _ _ hx
  exact ⟨_,⟨nz,entry,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem present (h : Ready m a) (mem : j ∈ shape.owned a) :
    ∃ b, m.blocks[j]? = some (some b) := by
  rcases inside.mp mem with (rfl|rfl)|eq
  · exact ⟨_,h.live.header⟩
  · exact ⟨_,h.live.cell.present⟩
  · obtain ⟨_,old,_⟩ := h.lease _ eq
    exact ⟨_,old.present⟩

theorem transport (h : Ready m a) (same : ∀ j ∈ shape.owned a, out.blocks[j]? = m.blocks[j]?)
    (zero : out.blocks[0]? = some none) (rt : out.constantFloor = none) : Ready out a := by
  refine ⟨⟨h.live.root,h.live.before,?_,h.live.cell.transport ?_ rt⟩,zero,?_⟩
  · exact (same _ (inside.mpr (.inl (.inl rfl)))).trans h.live.header
  · exact same _ (inside.mpr (.inl (.inr rfl)))
  · intro j x eq
    obtain ⟨nz,active⟩ := h.payload j x eq
    exact ⟨nz,(same _ (inside.mpr (.inr (by simp [point,eq])))).trans active⟩

end Ready

def rep : Class.Realization shape where
  resource γ a := tickets γ (permissions a)
  valid := Ready
  active h := ⟨_, h.live.header, rfl⟩
  present h := h.present
  keep h := h.transport

abbrev ledger := Class.table rep

end Transfer.Dynamic
