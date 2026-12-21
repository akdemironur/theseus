import MixIteratorCore
import Theseus.Framework.SeparationPlan

noncomputable section
namespace IteratorJoin.Mix
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

open Framework.Separation

def budget : Occurrence := ⟨``inventory,[0]⟩
def pointer : Occurrence := ⟨``inventory,[1,0]⟩
def vector : Occurrence := ⟨``inventory,[1,1]⟩
def shape : Separation.Target :=
  ⟨.pair (.leaf budget) (.pair (.leaf pointer) (.leaf vector)),
    .pair (.leaf vector) (.leaf budget),.leaf pointer⟩
def script : Script := ⟨shape.source,[2,0],shape.requests,shape.frame⟩

def columns (A F B : Assertion) : Table :=
  fun id => if id.path = [0] then A else if id.path = [1,0] then F else B

theorem extract (A F B : Assertion) : Take iprop(A ∗ F ∗ B) iprop(B ∗ A) F :=
  atTarget (s := script) (t := shape) (ρ := columns A F B)
    ⟨.pair (.leaf budget) (.pair (.leaf pointer) (.leaf vector)),
      .pair (.leaf vector) (.leaf budget),.leaf pointer⟩ (by decide)

theorem wrongIndex : valid {script with steps := [2,1]} shape = false := by decide

end IteratorJoin.Mix
