import Theseus.Control
import Theseus.ScalarTarget

namespace Theseus

/-- [basic.life]/1, [expr.new]/22–23 and CWG 2721. The reserved global
    placement operator returns the designated address. Reuse precedes
    evaluation of the new-initializer, which can itself throw. If it is
    absent, vacuous initialization starts a lifetime with no value to read. -/
inductive Placement (i : Info) (x : String) (k : Code) (vs : Stack) (m : Memory) :
    Option Expr → State → Prop where
  | reserve : Memory.SelectedTransition m x .reuse (.ok (owner, mid, a)) →
      Placement i x k vs m (some e) (.live (.eval e :: .commitPlacement i owner a :: k) vs mid)
  | vacuous : Memory.SelectedTransition m x .reuse (.ok (owner, mid, a)) →
      Placement i x k vs m none
        (.live (.initLocal i ⟨owner, .int, false⟩ a :: .push (.ptr a) :: k) (.uninit :: vs) mid)
  | failure : Memory.SelectedTransition m x .reuse (.error f) →
      Placement i x k vs m e (checked i (.error f))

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

/-- [expr.new]/25 and [new.delete.placement]. The matching global
    placement delete releases no storage. The failed object has no
    destructor or value to publish. -/
inductive PlacementAbort (i : Info) (x : String) (a : Addr) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | cancel : Memory.CancelPlacement m x a (.ok out) →
      PlacementAbort i x a k vs m (.live k vs out)
  | failure : Memory.CancelPlacement m x a (.error f) →
      PlacementAbort i x a k vs m (checked i (.error f))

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
