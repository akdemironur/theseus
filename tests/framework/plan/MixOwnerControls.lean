import MixOwnerCertificate
import Theseus.Framework.Reconstruction

namespace MixOwner
open Theseus Framework Framework.Automatic Library.Unique Campaign

/-- A projection must find the actual comparison under a guard. A
    different kind of statement cannot discharge either control. -/
def bothOrders (index : Nat) (m : Memory) (k : Code) (vs : Stack) (one : State) : Prop :=
  match (statements program)[index]? with
  | some (.branch (.binary _ _ (.binary i "!=" e r) _) _ _) =>
    incoming program i "!=" e r m k vs = both i "!=" e r m k vs ∧
    incoming program i "!=" e r m k vs ≠ [one]
  | _ => False

theorem rejectLostOrder (m : Memory) (k : Code) (vs : Stack) (one : State) :
    bothOrders 2 m k vs one ∧ bothOrders 3 m k vs one := by
  constructor
  all_goals
    refine ⟨rfl,?_⟩
    intro cut
    cases congrArg List.length cut

theorem rejectPointee : Separation.valid (script 1) splitGoal = false := by decide

theorem recover {V : View} {s : Site} {h : Holding} {zs : List Item} : Demand V s h zs := by
  fail_if_success
    cpp_reconstruct against (Demand V s h zs)
    | [] 1 => intro γ
    | [0] 0 =>
      cpp_take_checked (script 1) against splitGoal using
        (links (V.hold γ s (targetOf h)) (asset γ h) (V.items γ zs))
  guard_target =ₛ Demand V s h zs
  cpp_reconstruct against (Demand V s h zs)
  | [] 1 => intro γ
  | [0] 0 =>
    cpp_take_checked (script 0) against splitGoal using
      (links (V.hold γ s (targetOf h)) (asset γ h) (V.items γ zs))

#print axioms rejectLostOrder
#print axioms rejectPointee
#print axioms recover
end MixOwner
