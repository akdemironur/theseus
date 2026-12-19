import Theseus.Library.Method
import Theseus.Logic.Changes

/-! Calls that free existing objects, modify other owned objects and
retire every private slot. Sequential composition tracks all released
blocks, including when earlier holes occur in the next call's frame. -/
namespace Theseus.Library

structure Reclaim (m out : Memory) (cost : Nat) (written expired : Nat → Prop) : Prop where
  scopes : out.scopes = m.scopes
  runtime : out.constantFloor = none
  size : out.blocks.size = m.blocks.size + cost
  holes : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  dead : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  freed : ∀ j : Nat, expired j → out.blocks[j]? = some none
  same : ∀ j : Nat, j < m.blocks.size → ¬written j → out.blocks[j]? = m.blocks[j]?

namespace Reclaim
open Logic Logic.Indexed

variable {m mid out : Memory} {d n : Nat} {W V E F : Nat → Prop}
  {a : Addr} {b : Block} {g : Nat} {t : Ty} {v : Value}

theorem refl (rt : m.constantFloor = none) : Reclaim m m 0 W (fun _ => False) :=
  ⟨rfl,rt,rfl,by omega,fun _ h => h,fun _ bad => bad.elim,fun _ _ _ => rfl⟩

theorem write (h : Slot m a b g t .live v) (next : Value) (ok : W a.block) :
    Reclaim m (put m a b next) 0 W (fun _ => False) := by
  have change := Changes.write h next ok
  exact ⟨rfl,h.runtime,change.size,change.retired,change.dead,fun _ bad => bad.elim,change.same⟩

theorem mono (h : Reclaim m out d W E) (add : ∀ j, W j → V j) (drop : ∀ j, F j → E j) :
    Reclaim m out d V F :=
  {h with freed := fun j e => h.freed j (drop j e),
          same := fun j lt outside => h.same j lt (fun w => outside (add j w))}

theorem trans (h : Reclaim m mid d W E) (next : Reclaim mid out n W F) :
    Reclaim m out (d+n) W (fun j => E j ∨ F j) := by
  have size := h.size
  refine ⟨next.scopes.trans h.scopes,next.runtime,by rw [next.size,size,Nat.add_assoc],?_,
    fun j hd => next.dead j (h.dead j hd),?_,?_⟩
  · intro j lo hi
    rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
    · exact next.dead j (h.holes j lo lt)
    · exact next.holes j ge hi
  · rintro j (left|right)
    · exact next.dead j (h.freed j left)
    · exact next.freed j right
  · intro j lt outside
    exact (next.same j (by omega) outside).trans (h.same j lt outside)

theorem then_write (h : Reclaim m mid d W E) (slot : Slot mid a b g t .live v)
    (next : Value) (ok : W a.block) : Reclaim m (put mid a b next) d W E :=
  (h.trans (write slot next ok)).mono (fun _ a => a) (fun _ e => .inl e)

end Reclaim
end Theseus.Library
