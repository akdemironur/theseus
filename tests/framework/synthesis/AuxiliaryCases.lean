import Theseus.Framework.AuxiliaryMode
import Chain

/-! The ticket list after redirecting all next fields. Each step issues
the old head's resources with its new successor, then continues with
the same identity, payload and generation at the front of the prefix. -/
namespace Theseus.Tests.AuxiliaryCases
open Framework.Segments Logic Logic.Indexed Library Library.IntList ChainView
open Iris Iris.BI
local bi (IProp CppGF)

def relink (d : Shape α) (base : Addr) (kept : Batch) : List α → Batch
  | [] => kept
  | x::xs => relink d (d.loc x) (d.issue x base ++ kept) xs

theorem standard (x : Node) (xs : List Node) : (x::xs).reverse = xs.reverse ++ [x] := by
  cpp_aux_lookup

theorem generated (γ : GName) (xs : List Node) :
    tickets γ (relink shape .null [] xs) = tickets γ (shape.rows xs.reverse .null) := by
  fail_if_success cpp_aux_lookup
  cpp_aux

#print axioms generated
end Theseus.Tests.AuxiliaryCases
