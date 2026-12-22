import EraseReturned

/-! The write footprint is exactly the input interval. Framing uses
physical addresses, including adjacent indices of the same allocation. -/
noncomputable section
namespace Theseus.Tests.InferWipe.Returned
open Framework Framework.Buffer Framework.Physical Logic Logic.Indexed _root_.Erase
open Iris Iris.BI
local bi (IProp CppGF)

def bill (c : Input) (xs : List Int) := scheduled c xs 0 ++ [.spend 2]

def Inside (c : Input) (xs : List Int) (a : Addr) :=
  ∃ i, i < xs.length ∧ a = advance c.base i

theorem membership (n j i : Nat) (le : j ≤ n) :
    i ∈ Layout.indices n j ↔ j ≤ i ∧ i < n := by
  by_cases last : j = n
  · subst j
    simp [Layout.indices,Layout.latest]
  have lt : j+1 ≤ n := by omega
  rw [Layout.next lt,List.mem_cons,membership n (j+1) i lt]
  omega
termination_by n-j
decreasing_by omega

theorem marks (c : Input) (a : Addr) (js : List Nat) :
    (Physical.Projection.cell a).blocked (Layout.ops c js) = true ↔
      ∃ i ∈ js, a = advance c.base i := by
  induction js with
  | nil => simp [Layout.ops,Physical.Projection.blocked,writes,released]
  | cons j js ih =>
    rw [Layout.ops,Physical.Projection.append,Bool.or_eq_true,ih]
    have single : (Physical.Projection.cell a).blocked [.write (advance c.base j) c.gen] = true ↔
        a = advance c.base j := by simp [Physical.Projection.blocked,writes,released]
    rw [single]
    simp [or_comm]

theorem touches (c : Input) (xs : List Int) (a : Addr) :
    (Physical.Projection.cell a).blocked (bill c xs) = true ↔ Inside c xs a := by
  rw [bill,Physical.Projection.append,Bool.or_eq_true,scheduled,marks]
  simp [membership _ 0 _ (Nat.zero_le _),Physical.Projection.blocked,writes,released,Inside]

theorem atIndex (c : Input) (xs : List Int) (j : Nat) :
    (Physical.Projection.cell (advance c.base j)).blocked (bill c xs) = true ↔ j < xs.length := by
  rw [touches]
  constructor
  · rintro ⟨i,lt,addr⟩
    have eq := congrArg Addr.index addr
    simp [advance] at eq
    exact eq.symm ▸ lt
  · exact fun lt => ⟨j,lt,rfl⟩

structure Report (c : Input) (xs : List Int) (out : Memory) : Prop where
  exact : Edits c.caller out (bill c xs)
  keep : ∀ a, ¬ Inside c xs a → (Physical.Projection.cell a).Kept c.caller out
  slots : out.blocks.size = c.caller.blocks.size + 2

theorem zeroCost (c : Input) (js : List Nat) : spent (Layout.ops c js) = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [Layout.ops]
    simp only [spent,List.map_append,List.sum_append] at ih ⊢
    rw [ih]
    rfl

theorem receipt {c : Input} {xs : List Int} {out : Memory}
    (proof : Edits c.caller out (bill c xs)) : Report c xs out := by
  refine ⟨proof,?_,?_⟩
  · intro a away
    refine proof.frame.protect (.cell a) ?_
    exact Bool.eq_false_iff.mpr fun yes => away ((touches c xs a).mp yes)
  · have paid : spent (bill c xs) = 2 := by
      have none := zeroCost c (Layout.indices xs.length 0)
      simp only [bill,scheduled,spent,List.map_append,List.sum_append] at none ⊢
      rw [none]
      rfl
    rw [proof.frame.size,paid]

/-- A pure postcondition on the caller's actual store, with the original
mutable loan and arbitrary external frame at that same store. -/
theorem frame (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int)
    (i : Info) (arg len : Expr) (ptr : Eval program arg m (.ptr a) m)
    (sz : Eval program len m (.num xs.length) m) (r : Range m a xs.length)
    (valid : xs.length ≤ 2147483647) (room : m.blocks.size + 2 ≤ 2^31) :
    Expression γ program (.call i target.key [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Footprint m out a 2 ∧
        Report ⟨γ,m,a,g,xs.length,r⟩ xs out⌝ ∗ slice γ a g (List.replicate xs.length 0))) := by
  intro k vs
  apply Rule.consequence (checked γ m a g xs i arg len ptr sz r valid room k vs) (.rfl)
  intro e out ev
  iintro ⟨%h,X⟩
  iframe
  ipureintro
  exact ⟨h.1,h.2.1,h.2.2.1,receipt h.2.2.2⟩

theorem outsidePair {c : Input} {out : Memory} {a : Addr}
    (result : Report c [3,3,5] out) (start : c.base = advance a 1) :
    (Physical.Projection.cell a).Kept c.caller out ∧
      (Physical.Projection.cell (advance a 4)).Kept c.caller out := by
  constructor <;> apply result.keep <;> rintro ⟨i,lt,here⟩ <;>
    have eq := congrArg Addr.index here <;> simp [advance,start] at lt eq <;> omega

theorem aliasedCell (c : Input) :
    keep (bill c [3,3,5]) [.cell (advance c.base 1)] = [] := by
  have inside := (atIndex c [3,3,5] 1).mpr (by decide)
  simp [keep,inside]

theorem underpaid {c : Input} {xs : List Int} {out : Memory} (report : Report c xs out) :
    out.blocks.size ≠ c.caller.blocks.size + 1 := by rw [report.slots]; omega

#print axioms touches
#print axioms frame
#print axioms outsidePair
#print axioms aliasedCell
#print axioms underpaid
end Theseus.Tests.InferWipe.Returned
