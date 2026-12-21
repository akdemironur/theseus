import Theseus.Framework.AuxiliaryMode

/-! Each visited cell contributes one write to the low end of the
    finished region. This file has no import of the program or client. -/
namespace Theseus.Tests.EraseHelper

def Law := ∀ (v : Int) (xs : List Int),
  xs.foldl (fun ys _ => v :: ys) [] = List.replicate xs.length v

theorem library : Law := by
  intro v xs
  rw [List.foldl_flip_cons_eq_append (f := fun _ => v),List.map_const',
    List.reverse_replicate,List.append_nil]

theorem generated : Law := by
  intro v xs
  fail_if_success cpp_aux_lookup
  cpp_aux

#print axioms library
#print axioms generated
end Theseus.Tests.EraseHelper
