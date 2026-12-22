import TraceRule
import EraseSchedule
import RemoveMode

/-! One selected program, one input, one loop state. At index j the
history contains exactly the stores to the already-cleared suffix. -/
namespace Theseus.Tests.InferWipe.Returned
open Framework Framework.Buffer Framework.Physical Framework.Propagation
open Logic Logic.Indexed Templates TraceBuffer _root_.Erase

def scheduled (c : Input) (xs : List Int) (j : Nat) : List Physical.Atom :=
  Layout.ops c (Layout.indices xs.length j)

theorem beginAt (c : Input) (xs : List Int) : [.spend 0] = scheduled c xs xs.length := by
  simp [scheduled,Layout.indices,Layout.latest,Layout.ops]

theorem addWrite (c : Input) (xs : List Int) (j : Nat) (bound : j+1 ≤ xs.length) :
    scheduled c xs (j+1) ++ [.write (advance c.base j) c.gen] = scheduled c xs j := by
  unfold scheduled
  rw [Layout.next bound,Layout.ops]

def Goal := TraceBuffer.Contract program target.key (fun xs => xs.length ≤ 2147483647)
  (fun _ => 2) (fun xs => List.replicate xs.length 0) (fun c xs => scheduled c xs 0)

/-- Saturate the statement rules until the next loop or postcondition.
Every expression and lookup still uses the existing Buffer rules. -/
local macro "record_edits" : tactic =>
  `(tactic| repeat' first
    | apply Run.close
    | apply Run.done
    | apply Run.block
    | apply Run.sequence
    | (apply Run.decrease
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl
       case result => rfl)
    | apply Run.write
    | cpp_range_read_step
    | cpp_range_pure)

theorem execute (arm : Facts .erase) : Goal := by
  apply TraceBuffer.implement target (by rfl) (by rfl) (by decide) (by decide) (by decide)
  · intros; exact Nat.le_refl _
  intro c xs length ok room
  record_edits
  apply Run.loop sweep (plan arm Layout.model xs) (scheduled c xs) xs.length (by rfl)
  · exact ⟨Nat.le_refl _,Templates.Erase.init _ _⟩
  · rfl
  · rfl
  · exact (Layout.start xs).symm
  · exact beginAt c xs
  · intro j bound
    simp only [plan] at *
    record_edits
    simp only [rank,Templates.Erase.view]; omega
  · rintro (_|j) bound active
    · simp [plan,rank,Templates.Erase.view] at active
    simp only [plan] at *
    obtain ⟨le,before⟩ := bound
    obtain ⟨after,less⟩ := Templates.Erase.advance arm xs j le before
    record_edits
    all_goals first
      | (rw [Layout.model.width]; omega)
      | (refine ⟨j,⟨by omega,after⟩,less,?_,rfl,Layout.advanceData xs j le,addWrite c xs j le⟩
         rw [show (↑(j+1) : Int) - 1 = (j : Int) by omega]
         rfl)
  intro j bound done
  simp only [plan,rank,Templates.Erase.view] at done bound
  have zero : j = 0 := by omega
  subst j
  record_edits
  exact ⟨⟨_,rfl⟩,rfl,Layout.model.finish xs,rfl⟩

theorem checked : Goal := by infer_all .erase using execute

theorem body : Templates.Erase.Goal := TraceBuffer.forget checked

theorem client : VerifiedMain program (· = 17) (fun _ => False) :=
  EraseHelper.caller body

#print axioms execute
#print axioms checked
#print axioms body
#print axioms client

end Theseus.Tests.InferWipe.Returned
