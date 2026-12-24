import Theseus.ObjectReplacement
import Theseus.ScalarTarget

namespace Theseus

def placementCode (i : Info) (x : String) (e : Option Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.changeSelected x .reuse with
  | .error f => checked i (.error f)
  | .ok (owner, mid, a) =>
    match e with
    | none => .live (.initLocal i ⟨owner, .int, false⟩ a :: .push (.ptr a) :: k) (.uninit :: vs) mid
    | some init => .live (.eval init :: .commitPlacement i owner a :: k) vs mid

theorem placement_iff : Placement i x k vs m e t ↔ placementCode i x e k vs m = t := by
  constructor
  · intro h
    cases h with
    | reserve h | vacuous h | failure h => simp [placementCode, Memory.selectedTransition_iff.mp h]
  · rintro rfl
    unfold placementCode
    rcases h : m.changeSelected x .reuse with f | ⟨owner, mid, a⟩
    · exact .failure (Memory.selectedTransition_iff.mpr h)
    · cases e with
      | none => exact .vacuous (Memory.selectedTransition_iff.mpr h)
      | some => exact .reserve (Memory.selectedTransition_iff.mpr h)

def abortPlacement (i : Info) (x : String) (a : Addr) (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.cancelPlacement x a with
  | .error f => checked i (.error f)
  | .ok out => .live k vs out

theorem placementAbort_iff :
    PlacementAbort i x a k vs m t ↔ abortPlacement i x a k vs m = t := by
  constructor
  · intro h
    cases h with
    | cancel h | failure h => simp [abortPlacement, Memory.cancelPlacement_iff.mp h]
  · rintro rfl
    unfold abortPlacement
    cases h : m.cancelPlacement x a with
    | error => exact .failure (Memory.cancelPlacement_iff.mpr h)
    | ok => exact .cancel (Memory.cancelPlacement_iff.mpr h)

end Theseus
