import Theseus.TreeFrame
import Theseus.TreeInvariants
import Theseus.LocalEdit

namespace Theseus.Memory

/-- A checked path contains only lifetime primitives. Constructor bodies,
    field initialization and user destructors are separate machine steps. -/
inductive TreePath (p : Program) (key : ClassKey) :
    Memory → List ClassAction → Except Fault Memory → Prop where
  | done : TreePath p key m [] (.ok m)
  | stale : (∀ ids, ¬NestedSlot p m key.id key.name key ids) →
      TreePath p key m (op :: ops) (.error (.unsupported "invalid class destination"))
  | fail : NestedSlot p m key.id key.name key ids →
      TreeTransition m key ids op (.error f) → TreePath p key m (op :: ops) (.error f)
  | step : NestedSlot p m key.id key.name key ids →
      TreeTransition m key ids op (.ok mid) → TreePath p key mid ops result →
      TreePath p key m (op :: ops) result

def treeStep (p : Program) (key : ClassKey) (op : ClassAction) (m : Memory) : Except Fault Memory :=
  match m.treeAt? p key with
  | none => .error (.unsupported "invalid class destination")
  | some ids => m.changeTree key ids op

def runTreePath (p : Program) (key : ClassKey) (m : Memory) :
    List ClassAction → Except Fault Memory
  | [] => .ok m
  | op :: ops => treeStep p key op m >>= fun mid => runTreePath p key mid ops

theorem treePath_iff :
    TreePath p key m ops result ↔ runTreePath p key m ops = result := by
  constructor
  · intro h
    induction h with
    | done => rfl
    | stale no =>
      rename_i m _ _
      have absent : m.treeAt? p key = none := by
        cases h : m.treeAt? p key with
        | none => rfl
        | some ids => exact (no ids (treeAt_iff.mpr h)).elim
      simp [runTreePath, treeStep, absent, Bind.bind, Except.bind]
    | fail slot move =>
      simp [runTreePath, treeStep, treeAt_iff.mp slot, treeTransition_iff.mp move,
        Bind.bind, Except.bind]
    | step slot move _ ih =>
      simp [runTreePath, treeStep, treeAt_iff.mp slot, treeTransition_iff.mp move,
        Bind.bind, Except.bind, ih]
  · rintro rfl
    induction ops generalizing m with
    | nil => exact .done
    | cons op ops ih =>
      rw [runTreePath, treeStep]
      cases sel : m.treeAt? p key with
      | none => exact .stale (by intro ids slot; simpa [sel] using treeAt_iff.mp slot)
      | some ids =>
        dsimp only
        cases move : m.changeTree key ids op with
        | error _ => exact .fail (treeAt_iff.mpr sel) (treeTransition_iff.mpr move)
        | ok mid => exact .step (treeAt_iff.mpr sel) (treeTransition_iff.mpr move) ih

theorem TreeTransition.slot {m out : Memory} {key : ClassKey} {id name : String}
    (move : TreeTransition m key ids op (.ok out))
    (slot : NestedSlot p m id name key ids) : NestedSlot p out id name key ids := by
  cases slot with
  | owned owner shape =>
    have root := owner
    cases root with
    | localSlot _ present => exact .owned (move.owner owner) (move.shape present shape)

end Theseus.Memory
