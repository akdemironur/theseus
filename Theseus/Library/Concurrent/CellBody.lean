import Theseus.Header
import Theseus.Library.Concurrent.CellLibrary
import Theseus.Library.Concurrent.CellSyntax

/-! Prove the reference increment once in any translation unit linked
to the same header. The proof uses neither main nor the worker bodies. -/
namespace Theseus.Library.Concurrent.Cell
open Logic

variable {p : Program} {x : Int}

def header (row col : Nat) := s!"examples/library/cell.hpp:{row}:{col}"

def body : List Stmt :=
  [.branch (.binary ⟨.bool,.prvalue,header 5 7⟩ "<" (read (header 5 7) "d0")
      (.lit ⟨.int,.prvalue,header 5 15⟩ 2147483647))
    (.block [.eval (.unary ⟨.int,.lvalue,header 5 27⟩ "++" false
      (.var ⟨.int,.lvalue,header 5 29⟩ "d0"))]) .skip,
   .ret (some (read (header 6 10) "d0"))]

theorem bumpBody (ok : Fits x) :
    Logic.Source.Body p "d0" x body (next x) (next x) := by
  unfold body read
  apply Logic.Source.Body.branch (Logic.Source.Test.lt ⟨rfl,rfl,rfl⟩
    Logic.Source.Reads.param (Logic.Source.Reads.lit (n:=2147483647) rfl))
  · intro lt
    rw [next,ite_eq_left lt]
    have bound : Fits (x+1) := by unfold Fits at *; omega
    exact .next (.block (.inc rfl bound)) (.ret .param rfl rfl)
  · intro stop
    rw [next,ite_eq_right stop]
    exact .next .skip (.ret .param rfl rfl)

/-- The body has no scheduler premises and can be used at any canonical
reference, including at the saturation limit. -/
theorem implementation (link : Header.Linked library p) : Spec p := by
  have found : p.funcs.find? (·.name == refName "bump") =
      some ⟨refName "bump",[⟨"d0",.int,true⟩],.int,.block body,false⟩ := link.function rfl
  intro x m a b h canon ok i k vs
  exact (bumpBody ok).invoke found (by decide) rfl h canon i k vs

end Theseus.Library.Concurrent.Cell
