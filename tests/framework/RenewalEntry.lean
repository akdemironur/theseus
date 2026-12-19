import Theseus.Framework.Renewal
import Theseus.Library.Execution

namespace Renew.Tests
open Theseus Logic Logic.Indexed Framework Iris Iris.BI
local bi (IProp CppGF)

/-- This helper is for positive input witnesses only. -/
def pending : State → Bool
  | .live (.eval (.place ..) :: _) .. => true
  | _ => false

def before (p : Program) : Nat → State → State
  | 0,s => s
  | fuel+1,s =>
    if pending s then s
    else match step p s with
      | none => s
      | some (_,t) => before p fuel t

theorem path (p : Program) (n : Nat) (s : State) : Reaches p .all s (before p n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    rw [before]
    split
    · exact .refl
    split
    · exact .refl
    next _ t hs => exact .cons (step_sound hs) (ih t)

variable {p : Program} {d : Definition p} {s : PlacementSite d} {id : String} {m : Memory}
  {a : Addr} {b : Block} {ph : Phase} {v : Value}

/-- Build a consistent ghost heap and issue both resources, including
for an explicitly ended object. This starts with an empty authority.
It cannot be used to add an extra copy to a caller's existing heap. -/
theorem issue (slot : Memory.IntSlot m id a b) (phase : b.phase = ph)
    (stored : b.cells.getD a.index b.fill = v) (typed : Shape .int v) :
    ⊢ |==> ∃ γ, heap γ m ∗ owner γ a.block .auto .int 1 ∗
      cell γ a b.generation .int ph v := by
  unfold heap owner cell
  let only : Facts := fun k e => Valid m k e ∧ k = ownerKey a.block
  let empty : Facts := fun _ _ => False
  have own : only (ownerKey a.block) (.owner .auto .int 1) :=
    ⟨.allocation (b := b) ⟨slot.nonnull,slot.block,slot.kind,slot.type,slot.size⟩,rfl⟩
  have entry : Valid m (cellKey a) (.cell b.generation .int ph v) := .element (b := b) (a := a)
    ⟨slot.nonnull,slot.block,by rw [slot.start,slot.size]; decide,slot.type,rfl,
     by simp [Memory.cellPhase,slot.scalar,phase],stored,typed,
     by simpa [Memory.inConstant] using slot.runtime⟩
  have distinct : ∀ e, ¬only (cellKey a) e := by
    rintro e ⟨_,same⟩
    simp [ownerKey,cellKey] at same
  imod inventory.allocate empty with ⟨%γ,W⟩
  have first := inventory.issue (γ := γ) (P := empty) (fun _ h => h) (fun _ _ _ h => h.elim) own
  imod first $$ W with ⟨W,A⟩
  imod inventory.issue distinct (fun _ _ _ h => h.1) entry $$ W with ⟨W,C⟩
  imodintro
  iexists γ
  iframe

def Reachable (s : PlacementSite d) (ph : Phase) (v : Value) : Prop :=
  ∃ k vs m id a b, Reaches p .all (initial p) (.live (.eval s.expression :: k) vs m) ∧
    Memory.IntSlot m id a b ∧ m.lookup s.name = .ok (.loc a) ∧ b.phase = ph ∧
    iprop(⊢ |==> ∃ γ, heap γ m ∗ owner γ a.block .auto .int 1 ∗ cell γ a b.generation .int ph v)

theorem enter {k : Code} {vs : Stack} (s : PlacementSite d)
    (run : Reaches p .all (initial p) (.live (.eval s.expression :: k) vs m))
    (_resolve : m.localOwner? s.name = some id) (full : m.intSlot? id = some (a,b))
    (name : m.lookup s.name = .ok (.loc a)) (phase : b.phase = ph)
    (stored : b.cells.getD a.index b.fill = v) (typed : Shape .int v) :
    Reachable s ph v :=
  ⟨_,_,_,_,_,_,run,Memory.intSlot_iff.mp full,name,phase,
    issue (Memory.intSlot_iff.mp full) phase stored typed⟩
end Renew.Tests
