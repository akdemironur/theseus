import tests.framework.plan.ExtractionSites
import Theseus.Framework.SeparationPlan

/-! Reconstruct the four original judgments without the proposer.
    The same opaque assertion may occur in any number of slots. -/
namespace Theseus.Tests.Extraction
open Framework Framework.Separation Logic Iris Iris.BI
local bi (IProp CppGF)
noncomputable section

def left : Occurrence := ⟨``Routes.third,[0]⟩
def middle : Occurrence := ⟨``Routes.third,[1,0]⟩
def right : Occurrence := ⟨``Routes.third,[1,1]⟩
def tree := Tree.pair (.leaf left) (.pair (.leaf middle) (.leaf right))

def takeOne : Separation.Target := ⟨tree,.leaf right,.pair (.leaf left) (.leaf middle)⟩
def takeBoth : Separation.Target := ⟨tree,.pair (.leaf right) (.leaf left),.leaf middle⟩

def headId : Occurrence := ⟨``Routes.swapFrame,[0,0]⟩
def nextId : Occurrence := ⟨``Routes.swapFrame,[0,1]⟩
def lastId : Occurrence := ⟨``Routes.swapFrame,[1]⟩
def swapRest : Separation.Target :=
  ⟨.pair (.pair (.leaf headId) (.leaf nextId)) (.leaf lastId),
   .leaf headId,.pair (.leaf lastId) (.leaf nextId)⟩

def freeze (t : Separation.Target) (is : List Nat) : Script := ⟨t.source,is,t.requests,t.frame⟩
def single := freeze takeOne [2]
def double := freeze takeBoth [2,0]
def swap := freeze swapRest [0]

def columns (A F B : Assertion) : Table := fun i =>
  match i.path with
  | [0] | [0,1] => A
  | [1,0] | [1] => F
  | _ => B

variable (A F B : Assertion)

theorem source : Link (columns A F B) tree iprop(A ∗ F ∗ B) :=
  .pair (.leaf left) (.pair (.leaf middle) (.leaf right))

theorem oneLinks : Links (columns A F B) takeOne iprop(A ∗ F ∗ B) B iprop(A ∗ F) :=
  ⟨source A F B,.leaf right,.pair (.leaf left) (.leaf middle)⟩

theorem bothLinks : Links (columns A F B) takeBoth iprop(A ∗ F ∗ B) iprop(B ∗ A) F :=
  ⟨source A F B,.pair (.leaf right) (.leaf left),.leaf middle⟩

theorem swapLinks : Links (columns A F B) swapRest iprop((B ∗ A) ∗ F) B iprop(F ∗ A) :=
  ⟨.pair (.pair (.leaf headId) (.leaf nextId)) (.leaf lastId),
    .leaf headId,.pair (.leaf lastId) (.leaf nextId)⟩

theorem checked : Routes := by
  constructor
  · intro a f b
    cpp_take_checked single against takeOne using (oneLinks a f b)
  · intro a f b
    cpp_take_checked double against takeBoth using (bothLinks a f b)
  · intro a f b
    cpp_take_checked swap against swapRest using (swapLinks a f b)

/-- A caller may supply the frame link separately, including after
    examining the planned order. -/
theorem manual (fr : Link (columns A F B) takeOne.frame iprop(A ∗ F)) :
    Take iprop(A ∗ F ∗ B) B iprop(A ∗ F) :=
  atTarget (t := takeOne) (s := single) (ρ := columns A F B)
    ⟨source A F B,.leaf right,fr⟩ (by decide)

theorem repeated : Take iprop(A ∗ A ∗ A) iprop(A ∗ A) A :=
  checked.both A A A

end
end Theseus.Tests.Extraction
