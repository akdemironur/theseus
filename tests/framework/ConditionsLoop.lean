import Theseus.Framework.VCMode
import Program
open Theseus Framework Framework.Buffer

namespace Erase

def erased (xs : List Int) (k : Nat) := xs.take k ++ List.replicate (xs.length-k) 0

theorem lengthOf (xs : List Int) (k : Nat) : (erased xs k).length = xs.length := by
  simp [erased]
  omega

def remaining (xs : List Int) : Loop Nat where
  valid k := k ≤ xs.length
  slots _ := 2
  locals k := [k]
  data := erased xs
  rank k := k

def target := cpp_select% (definition program "_Z9clear_allPii")
def sweep := cpp_select% (target.position 0)
def other := cpp_select% ((cpp_select% (definition program "_Z9clear_oneRi")).position 0)

theorem oneMore (xs : List Int) (k : Nat) (bound : k + 1 ≤ xs.length) :
    (erased xs (k+1)).set k 0 = erased xs k := by
  have len : (xs.take k).length = k := by simp; omega
  unfold erased
  rw [List.take_succ_eq_append_getElem (by omega), List.append_assoc,
    List.set_append_right _ _ (by omega),len,Nat.sub_self,
    show xs.length-k = xs.length-(k+1)+1 by omega,List.replicate_succ]
  rfl

theorem wrong : ¬ (∀ (xs : List Int) (k : Nat), k + 1 ≤ xs.length → xs.set k 0 = xs) := by
  intro all
  exact (by decide : ([0] : List Int) ≠ [7]) (all [7] 0 (by decide))

set_option theseus.traceVC true in
theorem clearAll : Contract program target.key (fun xs => xs.length ≤ 2147483647)
    (fun _ => 2) (fun xs => List.replicate xs.length 0) := by
  cpp_range_enter target
  intro c xs length ok room
  cpp_vc_run
  fail_if_success cpp_vc_loop other using (remaining xs) xs.length
  cpp_vc_loop sweep using (remaining xs) xs.length
  cpp_report "loop.initiation"
  fail_if_success (cpp_replay "loop.initiation" => exact Nat.le_refl _); done
  fail_if_success (cpp_replay "unknown" => rfl)
  cpp_vc_auto
  · simp [remaining,erased]
  · intro k bound
    simp only [remaining] at *
    cpp_vc_run
  · rintro (_|k) bound active
    · exact absurd active (Nat.lt_irrefl _)
    simp only [remaining] at *
    cpp_vc_run
    cpp_report "index.pure.bound"
    cpp_replay "index.pure.bound" => rw [lengthOf]; omega
    cpp_vc_next k
    cpp_vc_auto
    cpp_report
    cpp_goal "next.footprint"
    cpp_replay "next.footprint" => exact oneMore xs k bound
  intro k _ done
  change k = 0 at done
  subst k
  cpp_vc_run
  exact ⟨⟨_,rfl⟩,rfl,by simp [remaining,erased]⟩

end Erase
