import Theseus.Applications.Reverse
import Theseus.Library.Reverse.Program
/-! Source proof of the open range contract on the native translation. -/
namespace Theseus.Applications.Range
open Framework Framework.Buffer Library.Reverse Logic Logic.Indexed
def selection := cpp_select% (definition program "_Z7reversePii")
theorem reverseNative : Spec program selection.key := by
  apply reference
  cpp_range_enter selection
  · intro xs _; unfold cost; omega
  intro c xs length ok room
  unfold admissible at ok
  unfold cost at room
  cpp_range_run
  cpp_range_loop (sweep xs) ⟨0,xs.length,xs⟩
  · exact Library.Reverse.Invariant.start xs
  · rintro ⟨i,n,ys⟩ inv
    have bounds := Library.Reverse.Invariant.bounds inv
    simp only [sweep,variant] at *
    cpp_range_run
  · rintro ⟨i,n,ys⟩ inv active
    obtain ⟨lt,hi,dec,x,y,l,r,step⟩ := Library.Reverse.Invariant.step inv active
    have bounds := Library.Reverse.Invariant.bounds inv
    simp only [sweep] at *
    cpp_range_run
    refine ⟨⟨i+1,n-1,_⟩,step,?_,?_,?_,rfl⟩
    · simp; omega
    · rw [Int.natCast_sub (by omega : 1 ≤ n), Int.natCast_add]; rfl
    · simp; omega
  · rintro ⟨i,n,ys⟩ inv done
    have bounds := Library.Reverse.Invariant.bounds inv
    have result := Library.Reverse.Invariant.exit inv done
    simp only [sweep] at *
    cpp_range_run
    exact ⟨⟨_,rfl⟩,by unfold cost; omega,result⟩
end Theseus.Applications.Range
