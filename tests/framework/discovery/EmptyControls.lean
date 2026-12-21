import EmptyInput
import EmptyExtensions

namespace EmptyControls
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic
set_option maxHeartbeats 850000

def first := cpp_select% (definition program "_Z10read_firstPii")
def inclusive := cpp_select% (definition program "_Z9inclusivePii")
def args (d : Definition program) := Scalar.layoutOf (α := Int) d fun a n _ => [.ptr a,.int n]
def one : Mutable.Post := fun _ _ _ v => v = .num 1
def anyResult : Mutable.Post := fun _ _ _ _ => True
def nilOnly (xs : List Int) (_ : Int) := xs = []

/-- Isolate the empty component. Even a vacuous result cannot justify
    the first subscript. The inclusive loop legitimately takes one step
    on empty input, outside the scope of this initial-stop rule. -/
example : True := by
  fail_if_success
    have reject1 : Empty program first.key (args first) nilOnly 3 anyResult := by
      cpp_empty_body first args anyResult
    exact True.intro
  fail_if_success
    have reject2 : Empty program inclusive.key (args inclusive) nilOnly 3 one := by
      cpp_empty_body inclusive args one
    exact True.intro
  fail_if_success
    have reject3 : Empty Demo.program IndependentCount.selected.key IndependentCount.layout nilOnly 5 one := by
      cpp_empty_body IndependentCount.selected IndependentCount.layout one
    exact True.intro
  fail_if_success
    have reject4 : Empty Demo.program IndependentCount.selected.key IndependentCount.layout nilOnly 6 anyResult := by
      cpp_empty_body IndependentCount.selected IndependentCount.layout anyResult
    exact True.intro
  trivial

/-- A successful local comparison under the same restricted domain. -/
theorem sameInput : Empty Demo.program IndependentCount.selected.key
    IndependentCount.layout nilOnly 5 anyResult := by
  cpp_empty_body IndependentCount.selected IndependentCount.layout anyResult

/-- The reviewer must also notice an allocated proof behind a helper. -/
theorem concealed : IndependentCount.spec := IndependentCount.correct

#print axioms sameInput
end EmptyControls
