import PhysicalInvoke

/-! Perturb only a terminal row. A bad row disagrees with the same model
even before the effect proof or invocation is accepted. -/
noncomputable section
namespace Theseus.Tests.PhysicalScan
open Framework Framework.Physical Logic Logic.Indexed Library Library.Search
open Applications.Seek JointSearch Iris

/-- When hit is true perturb only the hit. Otherwise perturb exhaustion. -/
def extra (w : Window D) (m : Memory) (hit : Bool) : Table Nat Int :=
  { PhysicalSearch.table w m with
    rows := fun i ys => match ys with
    | [] => if hit then (PhysicalSearch.table w m).rows i []
        else [⟨PhysicalSearch.comparison w m i ++ [.spend 1],none⟩]
    | x::xs => if hit ∧ x = w.key then
          [⟨PhysicalSearch.comparison w m i ++ PhysicalSearch.current w m i ++ [.spend 1],none⟩]
        else (PhysicalSearch.table w m).rows i (x::xs) }

theorem sameMiss (w : Window D) (m : Memory) (hit : Bool) (i : Nat)
    (x : Int) (xs : List Int) (miss : x ≠ w.key) :
    (extra w m hit).turn i (x::xs) = (PhysicalSearch.table w m).turn i (x::xs) := by
  simp [Table.turn,extra,miss]

theorem altered (w : Window D) (m : Memory) (i : Nat) (xs : List Int) :
    (extra w m false).cost i [] = some 3 ∧
    (extra w m true).cost i (w.key::xs) = some 4 ∧
    (extra w m true).cost i [] = some 2 ∧
    (extra w m false).cost i (w.key::xs) = some 3 := by
  refine ⟨rfl,?_,rfl,?_⟩
  · rw [Table.cost]
    simp only [Table.turn,extra,true_and,↓reduceIte]
    rfl
  · rw [Table.cost]
    simp only [Table.turn,extra,PhysicalSearch.table,Bool.false_eq_true,false_and,↓reduceIte]
    rfl

theorem rejected {p : Program} {w : Window D} {m : Memory} {γ : GName}
    (ops : Operations p w locs .object m (Objects.active w locs m)) (P : Assertion)
    (link : Header.Linked library p) (hit : Bool) :
    ¬ Physical.Checked (extra w m hit) (model ops P) γ (site link) := by
  intro bad
  have same (ys) := (bad.matchesPlan.cost w.first ys).trans
    ((PhysicalSearch.matchesPlan ops P).cost w.first ys).symm
  cases hit
  · have clash := same []
    rw [(altered w m w.first []).1,(PhysicalSearch.costs w m w.first []).1] at clash
    contradiction
  · have clash := same [w.key]
    rw [(altered w m w.first []).2.1,(PhysicalSearch.costs w m w.first []).2.1] at clash
    contradiction

theorem wrongFinal {w : Window D} {m : Memory} {xs : List Int} {z : Mark}
    {edits : List Atom} (report : Report w m xs z edits) :
    (PhysicalSearch.table w m).cost z.state z.rest ≠ some (fee z + 1) ∧
    spent edits ≠ 4 * (z.state - w.first) + (fee z + 1) ∧
    (z.rest ≠ [] → 0 < Propagation.rank (point w xs z)) := by
  rw [report.last,report.total,report.progress]
  exact ⟨fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (Option.some.inj h),
    by omega,List.length_pos_iff.mpr⟩

#print axioms sameMiss
#print axioms altered
#print axioms rejected
#print axioms wrongFinal
end Theseus.Tests.PhysicalScan
