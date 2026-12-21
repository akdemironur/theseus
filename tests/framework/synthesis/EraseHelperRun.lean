import EraseHelperLaw
import Theseus.Framework.Invoke
import Program

/-! The visited cells occur in descending index order. Each write
    prepends a value to the initialized suffix. Only its final contents
    and length require a fold lemma. -/
namespace Theseus.Tests.EraseHelper
open Framework Framework.Invoke Logic _root_.Erase

def image (v : Int) (xs : List Int) (j : Nat) :=
  xs.take j ++ (xs.drop j).reverse.foldl (fun ys _ => v :: ys) []

theorem newest (v x : Int) (earlier : List Int) :
    v :: earlier.reverse.foldl (fun ys _ => v :: ys) [] =
      (x::earlier).reverse.foldl (fun ys _ => v :: ys) [] := by
  cpp_aux_lookup

theorem write (v : Int) (xs : List Int) (j : Nat) (bound : j+1 ≤ xs.length) :
    (image v xs (j+1)).set j v = image v xs j := by
  have lt : j < xs.length := bound
  have len : (xs.take j).length = j := by simp; omega
  unfold image
  rw [List.take_succ_eq_append_getElem lt,List.append_assoc,
    List.set_append_right _ _ (by omega),len,Nat.sub_self,List.drop_eq_getElem_cons lt]
  exact congrArg (xs.take j ++ ·) (newest v xs[j] (xs.drop (j+1)))

def model (law : Law) : Countdown where
  image := image 0
  point _ _ := 0
  result xs := List.replicate xs.length 0
  start := by intro; simp [image]
  width := by
    intro xs j
    rw [image,law]
    simp only [List.length_append,List.length_take,List.length_replicate,List.length_reverse,
      List.length_drop]
    omega
  step := write 0
  finish := by
    intro xs
    rw [image,law]
    simp

def target := cpp_select% (definition program "_Z9clear_allPii")

abbrev Goal := Buffer.Contract program target.key (fun xs => xs.length ≤ 2147483647)
  (fun _ => 2) (fun xs => List.replicate xs.length 0)

theorem caller (contract : Goal) : VerifiedMain program (· = 17) (fun _ => False) := by
  cpp_client

theorem realize (law : Law) : Goal := by
  cpp_countdown target using (model law)

/-- Explicit comparator. Its theorem is downstream of the two other
    proofs and is unavailable to search. -/
theorem fold (v : Int) (xs acc : List Int) :
    xs.foldl (fun ys _ => v :: ys) acc = List.replicate xs.length v ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tail ih =>
    rw [List.foldl_cons,ih,List.length_cons,List.replicate_succ',List.append_assoc]
    rfl

theorem manual : Law := by
  intro v xs
  rw [fold,List.append_nil]

theorem byLibrary : Goal := realize library
theorem byHand : Goal := realize manual
theorem bySearch : Goal := realize generated

theorem libraryMain : VerifiedMain program (· = 17) (fun _ => False) := caller byLibrary
theorem manualMain : VerifiedMain program (· = 17) (fun _ => False) := caller byHand
theorem generatedMain : VerifiedMain program (· = 17) (fun _ => False) := caller bySearch

#print axioms write
#print axioms manual
#print axioms byLibrary
#print axioms byHand
#print axioms bySearch
#print axioms libraryMain
#print axioms manualMain
#print axioms generatedMain
end Theseus.Tests.EraseHelper
