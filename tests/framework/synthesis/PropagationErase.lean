import PropagationCases

/-! Bring the inferred relation into the complete array contract. The
physical buffer VC still checks every write, length and restored cell. -/
namespace Theseus.Tests.PropagationErase
open Framework Framework.Propagation PropagationCases Buffer Erase

def view (xs : List Int) (k : Nat) : Point :=
  ⟨xs.length,xs.length-k,xs.length-k,0⟩

def plan (mode : Method) (xs : List Int) : Buffer.Loop Nat where
  valid k := k ≤ xs.length ∧ holds (proposal .erase mode).facts (view xs k)
  slots _ := 2
  locals k := [k]
  data := erased xs
  rank k := rank (view xs k)

theorem init (mode : Method) (xs : List Int) :
    holds (proposal .erase mode).facts (view xs xs.length) := by
  simpa [view,start] using (PropagationCases.checked .erase mode).init xs.length

theorem advance (mode : Method) (xs : List Int) (k : Nat)
    (bound : k+1 ≤ xs.length) (before : holds (proposal .erase mode).facts (view xs (k+1))) :
    holds (proposal .erase mode).facts (view xs k) ∧
      rank (view xs k) < rank (view xs (k+1)) := by
  have go : allowed (profile .erase) (view xs (k+1)) .back := by
    change xs.length - (k+1) < xs.length
    omega
  have h := (PropagationCases.checked .erase mode).step before go
  have eq : move (profile .erase) (view xs (k+1)) = view xs k := by
    have offset : xs.length-(k+1)+1 = xs.length-k := by omega
    exact congrArg (fun t => Point.mk xs.length t t 0) offset
  rw [eq] at h
  exact h

theorem clear (mode : Method) :
    Contract program target.key (fun xs => xs.length ≤ 2147483647)
      (fun _ => 2) (fun xs => List.replicate xs.length 0) := by
  cpp_range_enter target
  intro c xs length ok room
  cpp_vc_run
  cpp_vc_loop sweep using (plan mode xs) xs.length
  cpp_vc_auto
  · exact ⟨Nat.le_refl _,init _ _⟩
  · simp [plan,erased]
  · intro k bound
    simp only [plan] at *
    cpp_vc_run
    simp only [rank,view]; omega
  · rintro (_|k) bound active
    · simp [plan,rank,view] at active
    simp only [plan] at *
    obtain ⟨le,before⟩ := bound
    obtain ⟨after,less⟩ := advance mode xs k le before
    cpp_vc_run
    cpp_replay "index.pure.bound" => rw [lengthOf]; omega
    cpp_vc_next k
    cpp_vc_auto
    all_goals first | exact oneMore xs k le | exact ⟨by omega,after⟩ | exact less
  intro k bound done
  simp only [plan,rank,view] at done bound
  have zero : k = 0 := by omega
  subst k
  cpp_vc_run
  exact ⟨⟨_,rfl⟩,rfl,by simp [plan,erased]⟩

#print axioms clear
end Theseus.Tests.PropagationErase
