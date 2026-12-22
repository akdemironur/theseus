import tests.framework.lowering.FindSymbolic
import tests.framework.lowering.SumSymbolic
import tests.framework.lowering.EntryChecked
import tests.framework.lowering.EntryComplete

/-! A functional statement at the actual invocation. The two typed bodies
implement the first matching candidate and the first sufficient running sum,
skipping index one. Total counts include the binding step. -/
namespace Theseus.Tests.Lowering.Symbolic
open Framework.Lower Framework.Lower.Entry EntryChecked

def visited : List Int := ((List.range 6).filter (· != 1)).map Int.ofNat

def reach (limit : Int) (acc : Int) : List Int → Int
  | [] => acc
  | i :: is => if acc + i ≥ limit then acc + i else reach limit (acc + i) is

theorem found (x : Int) :
    (search x).1 = ((visited.find? (· == x)).getD 6) := by
  have visit : visited = [0,2,3,4,5] := rfl
  rw [visit]
  simp only [search,List.find?_cons,List.find?_nil]
  repeat' first | rfl | split | contradiction | simp_all

theorem crossed (x : Int) : (accumulate x).1 = reach x 0 visited := by
  have visit : visited = [0,2,3,4,5] := rfl
  rw [visit]
  simp only [accumulate,reach,decide_eq_true_eq]
  repeat' first | rfl | split | omega

theorem allFind (site : String) (x : Int) :
    Complete program site (findArg ⟨1,0⟩) (findCaller (.num x))
      (.normal ((visited.find? (· == x)).getD 6)) ((search x).2+1) ((search x).2+1) := by
  rw [← found]
  exact complete findDispatch rfl (by simp [Flat,findCaller]) (searchBody x)

theorem allSum (site : String) (x : Int) :
    Complete program site (sumArg x) {} (.normal (reach x 0 visited))
      ((accumulate x).2+1) ((accumulate x).2+1) := by
  rw [← crossed]
  exact complete sumDispatch rfl (by simp [Flat]) (sumBody x)

#print axioms found
#print axioms crossed
#print axioms allFind
#print axioms allSum
end Theseus.Tests.Lowering.Symbolic
