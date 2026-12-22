import Imported
import Theseus.Framework.MutableInfer

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable

def selected := cpp_select% (definition program symbol)
def layout : Scalar.Layout Int := Scalar.layoutOf selected fun a n _ => [.ptr a, .int n]
def allowed (xs : List Int) (_ : Int) :=
  xs.length ≤ 2147483647 ∧ Mutable.Elements xs (fun v => 0 ≤ v ∧ v ≤ 2)
def writes := allCells

-- Deliberately weak. Check the exact same domain and six-slot budget.
def post : Mutable.Post := fun _ _ a v => v = .unit ∧ a.Pairwise (· ≤ ·)
def Claim (p : Program) : Prop :=
  Mutable.Contract p symbol layout allowed 6
    (fun xs k a v => outside writes xs k a ∧ post xs k a v)

theorem nonempty : allowed [2,1] 0 := by simp [allowed, Mutable.Elements] <;> omega

theorem Audit.loss : ([0,0] : List Int).Pairwise (· ≤ ·) ∧
    ¬ ([0,0] : List Int).Perm [2,1] := by
  refine ⟨by simp, fun h => ?_⟩
  have := h.mem_iff.mp (by decide : (0 : Int) ∈ [0,0])
  simp at this

theorem Audit.bounded (xs : List Int) (h : xs.length ≤ 2147483647)
    (_colors : Mutable.Elements xs (fun v => 0 ≤ v ∧ v ≤ 2)) :
    xs.length < 2147483648 := Nat.lt_succ_of_le h

theorem Audit.redundancy (xs : List Int) :
    xs.length ≤ 2147483647 ↔ (xs.length ≤ 2147483647 ∧ xs.length < 2147483648) := by
  omega

end App
