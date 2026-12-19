import Theseus.Framework.RangeMode
import Program

open Theseus Theseus.Framework Theseus.Framework.Buffer

namespace Campaign

def blank (xs : List Int) (k : Nat) := xs.take k ++ List.replicate (xs.length-k) 0
def tint (n k : Nat) := List.replicate (n-k) (1:Int) ++ List.replicate k 0

theorem blankStep (xs : List Int) (k : Nat) (bound : k + 1 ≤ xs.length) :
    (blank xs (k+1)).set k 0 = blank xs k := by
  have len : (xs.take k).length = k := by simp; omega
  unfold blank
  rw [List.take_succ_eq_append_getElem (by omega), List.append_assoc,
    List.set_append_right _ _ (by omega),len,Nat.sub_self,
    show xs.length-k = xs.length-(k+1)+1 by omega,List.replicate_succ]
  rfl

theorem tintStep (n k : Nat) (bound : k+1 ≤ n) :
    (tint n (k+1))[n-(k+1)]? = some 0 ∧
    (tint n (k+1)).set (n-(k+1)) 1 = tint n k := by
  unfold tint
  constructor
  · rw [List.getElem?_append_right (by simp)]
    simp [List.replicate_succ]
  · rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
      show n - k = n - (k+1) + 1 by omega, List.replicate_succ' (a := (1:Int)), List.append_assoc,
      List.replicate_succ]
    rfl

def firstPass (xs : List Int) : Loop Nat where
  valid k := k ≤ xs.length
  slots _ := 3
  locals k := [xs.length,k]
  data := blank xs
  rank k := k

def secondPass (n : Nat) : Loop Nat where
  valid k := k ≤ n
  slots _ := 3
  locals k := [n,↑(n-k : Nat)]
  data := tint n
  rank k := k

def target := cpp_select% (definition program "_Z5paintPii")

theorem paintNative : Contract program target.key (fun xs => xs.length ≤ 2147483647)
    (fun _ => 3) (fun xs => List.replicate xs.length 1) := by
  cpp_range_enter target
  intro c xs length ok room
  cpp_range_run
  cpp_range_loop (firstPass xs) xs.length
  · exact Nat.le_refl _
  · simp [firstPass,blank]
  · intro k bound
    simp only [firstPass] at *
    cpp_range_run
  · rintro (_|k) bound active
    · exact absurd active (Nat.lt_irrefl _)
    simp only [firstPass] at *
    have cell : k < (blank xs (k+1)).length := by simp [blank]; omega
    have hit := List.getElem?_eq_getElem cell
    cpp_range_run
    cpp_range_if (1 < k+1)
    all_goals
      refine ⟨k,by omega,by omega,?_,rfl,blankStep xs k bound⟩
      rw [show (↑(k+1 : Nat):Int)-1 = k by omega]; rfl
  rintro k _ done
  change k = 0 at done
  subst k
  cpp_range_loop (secondPass xs.length) xs.length
  · exact Nat.le_refl _
  · simp [firstPass,secondPass]; rfl
  · simp [firstPass,secondPass,blank,tint]
  · intro k bound
    simp only [secondPass] at *
    cpp_range_run
  · rintro (_|k) bound active
    · exact absurd active (Nat.lt_irrefl _)
    simp only [secondPass] at *
    obtain ⟨hit,step⟩ := tintStep xs.length k bound
    cpp_range_run
    refine ⟨k,by omega,by omega,?_,rfl,step⟩
    rw [show (↑(xs.length-(k+1)):Int)+1 = ↑(xs.length-k) by omega]; rfl
  intro k _ done
  change k = 0 at done
  subst k
  cpp_range_run
  exact ⟨⟨_,rfl⟩,rfl,by simp [secondPass,tint]⟩

end Campaign
