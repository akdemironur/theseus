import Theseus.Memory

/-! Leaving a scope of completely retired locals only pops the scope.
No prior destructor action can resurrect storage. -/
namespace Theseus.Library.EmptyScope

def reclaimed (m : Memory) := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)

variable {m : Memory}

private theorem expire (clean : reclaimed m) (j : Nat) : m.expire j = m := by
  cases h : m.blocks[j]? with
  | none => cases e : m.blocks.size <;> simp [Memory.expire,e,Memory.retire,h]
  | some block =>
    cases block with
    | none => cases e : m.blocks.size <;> simp [Memory.expire,e,Memory.retire,h]
    | some b => exact (clean _ _ h).elim

theorem leave {sc : Scope} {rest : List Scope} (scope : m.scopes = sc :: rest) (clean : reclaimed m) :
    m.leave = {m with scopes := rest} := by
  simp only [Memory.leave,scope]
  generalize sc.owned = ids
  induction ids with
  | nil => rfl
  | cons j ids ih =>
    have step := expire (m := {m with scopes := rest}) clean j
    rw [List.foldl_cons]
    cases h : m.blocks[j]? with
    | none => simpa only [h,step] using ih
    | some block =>
      cases block with
      | none => simpa only [h,step] using ih
      | some b => exact (clean _ _ h).elim
end Theseus.Library.EmptyScope
