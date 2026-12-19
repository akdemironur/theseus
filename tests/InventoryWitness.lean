import Theseus.Library.Dynamic.InventoryWitness
import Theseus.Library.Dynamic.Program
import Theseus.Library.Execution

/-! The small imported array example admits direct kernel reduction of
the observed word. The other cases test the schedule relation alone. -/
namespace Theseus.InventoryTest
open AllocationTrace Library.Dynamic

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem array_schedule :
    ∃ events, Projection program .all (initial program) events (.final (.normal 30)) ∧
      Matches [] [] [.acquire true 5, .release 0] events :=
  inventory_sound (Library.Execution.completed 300 (by decide +kernel)) (by decide +kernel)

def table : Token := ⟨3,true,5⟩
def item : Token := ⟨9,false,1⟩
def order : Schedule := [.acquire true 5,.acquire false 1,.release 1,.release 0]
def start : List Event := [.acquire table,.acquire item]

example : Matches [] [] order (start ++ [.release item,.release table,.boundary []]) :=
  conforms_iff.mp (by decide)

example : ¬ Matches [] [] order (start ++ [.release table,.release item,.boundary []]) := by
  rw [← conforms_iff]; decide

example : ¬ Matches [] [] order (start ++ [.release item,.release item,.boundary []]) := by
  rw [← conforms_iff]; decide

example : ¬ Matches [] [] order
    (start ++ [.release item,.release ⟨3,true,4⟩,.boundary []]) := by
  rw [← conforms_iff]; decide

example : ¬ Matches [] [] [.acquire true 5] [.acquire table,.boundary []] := by
  rw [← conforms_iff]; decide

example : ¬ Matches [] [] [.acquire true 5,.release 0,.acquire true 5,.release 1]
    [.acquire table,.release table,.acquire table,.release table,.boundary []] := by
  rw [← conforms_iff]; decide

#print axioms array_schedule
#print axioms AllocationTrace.conforms_iff
#print axioms AllocationTrace.inventory_sound

end Theseus.InventoryTest
