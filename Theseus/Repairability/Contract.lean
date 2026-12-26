import Theseus.Repairability.Call
import Theseus.Repairability.Replace
import Theseus.Behavior

namespace Theseus.Repairability

abbrev Cases := List (State × Int)

def Returns (p : Program) (s : State) (z : Int) : Prop :=
  Behavior.MustReach p s (.final (.normal z)) (fun x y => RollbackTrace.observe x y = [])

/-- The caller may hide the retired slots left by the callee's private
    frame. The second clause checks that erasing these slots does not
    invalidate a guaranteed outcome, including termination and quietness.
    Neither clause refers to a test's desired answer. -/
def ReturnCut (p : Program) (s t : State) : Prop :=
  ∃ k vs m, ∃ n : Nat, t = .live k vs m ∧
    let actual := State.live k vs {m with blocks := m.blocks ++ Array.replicate n none}
    Reaches p .all s actual ∧ ∀ z, Returns p actual z → Returns p t z

/-- A semantic restriction on replacement bodies. In all contexts reached
    from the specified entries, calls with the same view must share at least
    one normal response. The view includes the function identity. The
    continuation can depend on the entire caller state. No hypothesis about
    the correctness of a replacement is needed. -/
def Admissible (p : Program) (cases : Cases) (view : Lens) (allowed : Act → Prop) : Prop :=
  ∃ active : State → Prop,
    (∀ q ∈ cases, active q.1) ∧
    (∀ s t, active s → view s = none → Step p .all s t → active t) ∧
    ∀ key, ∃ a, allowed a ∧
      ∀ s resume, active s → view s = some (key, resume) →
        ∃ t, resume a = some t ∧ active t ∧ ReturnCut p s t

def Correct (p : Program) (cases : Cases) : Prop :=
  ∀ q ∈ cases, Returns p q.1 q.2

def Impossible (p : Program) (names : List String) (cases : Cases)
    (view : Lens) (allowed : Act → Prop) : Prop :=
  ∀ body : String → Stmt,
    let patched := replaceBodies p names body
    Admissible patched cases view allowed → ¬ Correct patched cases

end Theseus.Repairability
