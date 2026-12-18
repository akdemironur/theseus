import Theseus.Control

namespace Theseus

/-- [basic.life]/1, [expr.new]/23 and CWG 2721. The reserved global
    placement operator returns the designated address. Reuse precedes
    evaluation of the new-initializer, which can itself throw. -/
inductive Placement (i : Info) (x : String) (e : Expr) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | reserve : Memory.ScalarTransition m x .reuse (.ok (mid, a)) →
      Placement i x e k vs m (.live (.eval e :: .commitPlacement i x a :: k) vs mid)
  | failure : Memory.ScalarTransition m x .reuse (.error f) →
      Placement i x e k vs m (checked i (.error f))

def placementCode (i : Info) (x : String) (e : Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.changeScalar x .reuse with
  | .error f => checked i (.error f)
  | .ok (mid, a) => .live (.eval e :: .commitPlacement i x a :: k) vs mid

theorem placement_iff : Placement i x e k vs m t ↔ placementCode i x e k vs m = t := by
  constructor
  · intro h
    cases h with
    | reserve h | failure h => simp [placementCode, Memory.scalarTransition_iff.mp h]
  · rintro rfl
    unfold placementCode
    rcases h : m.changeScalar x .reuse with f | ⟨mid, a⟩
    · exact .failure (Memory.scalarTransition_iff.mpr h)
    · exact .reserve (Memory.scalarTransition_iff.mpr h)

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
