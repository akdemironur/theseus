import AppLibrary
import Contract
import Theseus.Header

namespace App
open Theseus Theseus.Logic

theorem implementation {p : Program} (link : Header.Linked library p) : Spec p := by
  intro n fit
  unfold remaining
  cpp_verify using link

end App

namespace App.Restock
open Theseus Theseus.Framework Theseus.Framework.Buffer

def contents (xs : List Int) (k : Nat) :=
  xs.take k ++ List.replicate (xs.length - k) 4

theorem size (xs : List Int) (k : Nat) : (contents xs k).length = xs.length := by
  simp [contents]
  omega

theorem advance (xs : List Int) (k : Nat) (inside : k + 1 ≤ xs.length) :
    (contents xs (k + 1)).set k 4 = contents xs k := by
  have prefixSize : (xs.take k).length = k := by simp; omega
  unfold contents
  rw [List.take_succ_eq_append_getElem (by omega), List.append_assoc,
    List.set_append_right _ _ (by omega), prefixSize, Nat.sub_self,
    show xs.length - k = xs.length - (k + 1) + 1 by omega, List.replicate_succ]
  rfl

def pending (xs : List Int) : Loop Nat where
  valid k := k ≤ xs.length
  locals k := [k]
  data := contents xs
  slots _ := 2
  rank k := k

def target := cpp_select% (definition library "_Z7restockPii")

theorem restock {p : Program} (link : Header.Linked library p) :
    Contract p target.key (fun xs => xs.length ≤ 2147483647)
      (fun _ => 2) (fun xs => List.replicate xs.length 4) := by
  apply Buffer.implement (target.link link) rfl rfl rfl (by decide) (of_decide_eq_true rfl)
  · intro xs _
    exact Nat.le_refl 2
  intro c xs length ok room
  cpp_vc_run
  cpp_vc_loop (cpp_select% ((target.link link).position 0)) using (pending xs) xs.length
  cpp_vc_auto
  · simp [pending, contents]
  · intro k bound
    simp only [pending] at *
    cpp_vc_run
  · rintro (_|k) bound active
    · exact absurd active (Nat.lt_irrefl _)
    simp only [pending] at *
    cpp_vc_run
    cpp_replay "index.pure.bound" => rw [size]; omega
    cpp_vc_next k
    cpp_vc_auto
    cpp_replay "next.footprint" => exact advance xs k bound
  intro k _ done
  change k = 0 at done
  subst k
  cpp_vc_run
  exact ⟨⟨_,rfl⟩,rfl,by simp [pending, contents]⟩

end App.Restock
