import Theseus.Framework.MutableInfer

/-! In-place updates with a scalar argument. Combine the postcondition
    inside the writable region with preservation everywhere else. -/
namespace Theseus.Framework.Buffer.Mutable

inductive UpdateOp where
  | zeroPrefix | zeroSuffix | indexPrefix | indexSuffix | fill | zeroKey | classify | clampMin | clampMax
  deriving BEq

namespace UpdateOp

/-- Compare the signed limit to the index directly. Negative limits select
    an empty prefix and the entire suffix. -/
def writes : UpdateOp → List Int → Int → Nat → Prop
  | .zeroPrefix | .indexPrefix => fun _ k j => (j : Int) < k
  | .zeroSuffix | .indexSuffix => fun _ k j => k ≤ (j : Int)
  | .zeroKey => fun xs k j => cell xs j = k
  | .clampMin => fun xs k j => cell xs j < k
  | .clampMax => fun xs k j => k < cell xs j
  | .fill | .classify => allCells

instance (op : UpdateOp) (xs : List Int) (k : Int) (j : Nat) : Decidable (op.writes xs k j) := by
  cases op <;> simp only [writes, allCells] <;> infer_instance

private def value (op : UpdateOp) (xs : List Int) (k : Int) (j : Nat) : Int :=
  match op with
  | .zeroPrefix => if (j : Int) < k then 0 else cell xs j
  | .zeroSuffix => if k ≤ (j : Int) then 0 else cell xs j
  | .indexPrefix => if (j : Int) < k then j else cell xs j
  | .indexSuffix => if k ≤ (j : Int) then j else cell xs j
  | .fill => k
  | .zeroKey => if cell xs j = k then 0 else cell xs j
  | .classify => if cell xs j < k then 0 else 1
  | .clampMin => if cell xs j < k then k else cell xs j
  | .clampMax => if k < cell xs j then k else cell xs j

def output (op : UpdateOp) (xs : List Int) (k : Int) : List Int :=
  (List.range xs.length).map (op.value xs k)

theorem output_length (op : UpdateOp) (xs : List Int) (k : Int) :
    (op.output xs k).length = xs.length := by
  simp [output]

private def rule (op : UpdateOp) (xs : List Int) (k : Int) (j : Nat) (x : Int) : Prop :=
  match op with
  | .zeroPrefix | .zeroSuffix | .zeroKey => op.writes xs k j → x = 0
  | .indexPrefix | .indexSuffix => op.writes xs k j → x = j
  | .clampMin | .clampMax => op.writes xs k j → x = k
  | .fill => x = k
  | .classify => (cell xs j < k → x = 0) ∧ (k ≤ cell xs j → x = 1)

def post (op : UpdateOp) (xs : List Int) (k : Int) (ys : List Int) : Prop :=
  Each ys (op.rule xs k)

private theorem rule_iff (op : UpdateOp) (xs : List Int) (k : Int) (j : Nat) (x : Int) :
    (¬ op.writes xs k j → x = cell xs j) ∧ op.rule xs k j x ↔ x = op.value xs k j := by
  cases op <;> simp only [rule, writes, value, allCells, not_true_eq_false, false_implies, true_and]
  all_goals split <;> grind

theorem output_iff (op : UpdateOp) {xs ys : List Int} {k : Int} (len : ys.length = xs.length) :
    outside op.writes xs k ys ∧ op.post xs k ys ↔ ys = op.output xs k := by
  have atIndex (j : Nat) (hj : j < xs.length) : cell (op.output xs k) j = op.value xs k j := by
    simp [cell, output, List.getElem?_range hj]
  constructor
  · rintro ⟨frame, ok⟩
    refine cell_ext (len.trans (op.output_length xs k).symm) ?_
    intro j hj
    rw [atIndex j (len ▸ hj)]
    exact (op.rule_iff xs k j _).mp ⟨frame j hj, ok j hj⟩
  · rintro rfl
    have both (j : Nat) (hj : j < (op.output xs k).length) :=
      (op.rule_iff xs k j _).mpr (atIndex j (len ▸ hj))
    exact ⟨fun j hj => (both j hj).1, fun j hj => (both j hj).2⟩

end UpdateOp
end Theseus.Framework.Buffer.Mutable
