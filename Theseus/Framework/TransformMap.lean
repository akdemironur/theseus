import Theseus.Framework.MutableBridge
import Theseus.Framework.MutableVC

/-! Pointwise in-place transformations. The prover uses implications for
    boundary cases. The caller gets an executable function on whole slices. -/
namespace Theseus.Framework.Buffer.Mutable

inductive MapOp where
  | delay | rotateLeft | rectify | numberRows | reflect
  | pairMin | pairMax | markRise | markFall | markChange | markEqual
  deriving BEq

namespace MapOp

private def value (op : MapOp) (xs : List Int) (j : Nat) : Int :=
  match op with
  | .delay => cell xs (j - 1)
  | .rotateLeft => if j + 1 < xs.length then cell xs (j + 1) else cell xs 0
  | .rectify => max 0 (cell xs j)
  | .numberRows => (j : Int) + 1
  | .reflect => if j + j < xs.length then cell xs j else cell xs (xs.length - 1 - j)
  | .pairMin =>
    if j + 1 < xs.length then min (cell xs j) (cell xs (j + 1)) else cell xs j
  | .pairMax =>
    if j + 1 < xs.length then max (cell xs j) (cell xs (j + 1)) else cell xs j
  | .markRise =>
    if j + 1 < xs.length then if cell xs j < cell xs (j + 1) then 1 else 0 else 0
  | .markFall =>
    if j + 1 < xs.length then if cell xs (j + 1) < cell xs j then 1 else 0 else 0
  | .markChange =>
    if j + 1 < xs.length then if cell xs j ≠ cell xs (j + 1) then 1 else 0 else 0
  | .markEqual =>
    if j + 1 < xs.length then if cell xs j = cell xs (j + 1) then 1 else 0 else 0

/-- Read each source cell in the original slice. Delay repeats the first
    element since subtraction on natural indices saturates at zero. -/
def output (op : MapOp) (xs : List Int) : List Int :=
  (List.range xs.length).map (op.value xs)

theorem output_length (op : MapOp) (xs : List Int) : (op.output xs).length = xs.length := by
  simp [output]

private def rule (op : MapOp) (xs : List Int) (j : Nat) (x : Int) : Prop :=
  match op with
  | .delay => x = cell xs (j - 1)
  | .rotateLeft => (j + 1 < xs.length → x = cell xs (j + 1)) ∧
      (j + 1 = xs.length → x = cell xs 0)
  | .rectify => x = max 0 (cell xs j)
  | .numberRows => x = (j : Int) + 1
  | .reflect => (j + j < xs.length → x = cell xs j) ∧
      (xs.length ≤ j + j → x = cell xs (xs.length - 1 - j))
  | .pairMin =>
    (j + 1 < xs.length → x = min (cell xs j) (cell xs (j + 1))) ∧
      (j + 1 = xs.length → x = cell xs j)
  | .pairMax =>
    (j + 1 < xs.length → x = max (cell xs j) (cell xs (j + 1))) ∧
      (j + 1 = xs.length → x = cell xs j)
  | .markRise =>
    (j + 1 < xs.length → ((cell xs j < cell xs (j + 1) → x = 1) ∧ (cell xs (j + 1) ≤ cell xs j → x = 0))) ∧
      (j + 1 = xs.length → x = 0)
  | .markFall =>
    (j + 1 < xs.length → ((cell xs (j + 1) < cell xs j → x = 1) ∧ (cell xs j ≤ cell xs (j + 1) → x = 0))) ∧
      (j + 1 = xs.length → x = 0)
  | .markChange =>
    (j + 1 < xs.length → ((cell xs j ≠ cell xs (j + 1) → x = 1) ∧ (cell xs j = cell xs (j + 1) → x = 0))) ∧
      (j + 1 = xs.length → x = 0)
  | .markEqual =>
    (j + 1 < xs.length → ((cell xs j = cell xs (j + 1) → x = 1) ∧ (cell xs j ≠ cell xs (j + 1) → x = 0))) ∧
      (j + 1 = xs.length → x = 0)

def post (op : MapOp) (xs ys : List Int) : Prop := Each ys (op.rule xs)

private theorem rule_iff (op : MapOp) (xs : List Int) (j : Nat) (x : Int)
    (h : j < xs.length) : op.rule xs j x ↔ x = op.value xs j := by
  cases op <;> simp only [rule, value]
  all_goals split <;> grind

theorem output_iff (op : MapOp) {xs ys : List Int} (len : ys.length = xs.length) :
    op.post xs ys ↔ ys = op.output xs := by
  have atIndex (j : Nat) (hj : j < xs.length) : cell (op.output xs) j = op.value xs j := by
    simp [cell, output, List.getElem?_range hj]
  constructor
  · intro ok
    refine cell_ext (len.trans (op.output_length xs).symm) ?_
    intro j hj
    have h := len ▸ hj
    rw [atIndex j h]
    exact (op.rule_iff xs j _ h).mp (ok j hj)
  · rintro rfl j hj
    have h := len ▸ hj
    exact (op.rule_iff xs j _ h).mpr (atIndex j h)

end MapOp

theorem Contract.mapped {p : Program} {fn : String} {layout : Scalar.Layout Int}
    {domain : List Int → Int → Prop} {cost : Nat} {frame : List Int → Int → List Int → Prop}
    (op : MapOp)
    (run : Contract p fn layout domain cost
      (fun xs k a v => frame xs k a ∧ v = .unit ∧ op.post xs a))
    (args : ∀ a n, (layout a n 0).map Scalar.Arg.value = [.ptr a, .num n]) :
    Buffer.Contract p fn (fun xs => domain xs 0) (fun _ => cost) op.output :=
  run.project args (fun _ h => h) fun _ _ _ _ h len => ⟨h.2.1, (op.output_iff len).mp h.2.2⟩

end Theseus.Framework.Buffer.Mutable
