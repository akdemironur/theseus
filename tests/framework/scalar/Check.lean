import LowerBound
import CountEqual
import Theseus.Library.Execution

namespace Demo
open Theseus Framework.Buffer.Scalar Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- A caller need only supply the three expression reads and the ordinary
    slice preconditions. The postcondition preserves every original block. -/
def Query (name : String) (slots : Nat) (domain : List Int → Int → Prop)
    (answer : List Int → Int → Int) : Prop :=
  ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (key : Int)
    (i : Info) (ptr len arg : Expr),
    domain xs key → m.blocks.size + slots ≤ 2^31 →
    m.constantFloor = none → a.block < m.blocks.size → (xs ≠ [] → Range m a xs.length) →
    Eval program ptr m (.ptr a) m → Eval program len m (.num xs.length) m →
    Eval program arg m (.num key) m →
    Expression γ program (.call i name [ptr,len,arg]) m (slice γ a g xs)
      (fun e out events => iprop(⌜e = .value (.num (answer xs key)) ∧
        Fits (answer xs key) ∧ events = [] ∧ Framework.Buffer.Footprint m out a slots ∧
        (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)⌝ ∗ slice γ a g xs))

theorem lowerQuery : Query "_Z11lower_boundPKiii" 6 LowerBound.allowed
    (fun xs key => LowerBound.answer key xs) := by
  intro γ m a g xs key i ptr len arg valid room runtime within range data size value
  apply LowerBound.correct.call key valid room runtime within range
  exact .cons data (.cons size (.cons value .nil))

theorem countQuery : Query "_Z11count_equalPKiii" 5 CountEqual.allowed
    (fun xs key => xs.count key) := by
  intro γ m a g xs key i ptr len arg valid room runtime within range data size value
  apply CountEqual.correct.call key valid room runtime within range
  exact .cons data (.cons size (.cons value .nil))

def empty : View := ⟨{},⟨0,0⟩,[],rfl,by decide,by simp⟩

/-- No allocation or dummy element. The stack contains the three
    evaluated arguments in reverse order and no other operands. -/
def Zero (fn : String) (slots : Nat) : Prop :=
  ∀ (key : Int) (i : Info) (k : Code), ∃ out, StateAt empty out slots [] ∧
    To program (.live (.invoke i fn [0,1,2] :: k) [.num key,.num 0,.ptr ⟨0,0⟩] empty.caller)
      (.live k [.num 0] out)

theorem lowerEmpty : Zero "_Z11lower_boundPKiii" 6 := by
  intro key i k
  exact (LowerBound.correct empty key ⟨by decide,.nil⟩ (by decide) i k [] [0,1,2]
    [.num key,.num 0,.ptr ⟨0,0⟩] rfl).2

theorem countEmpty : Zero "_Z11count_equalPKiii" 5 := by
  intro key i k
  exact (CountEqual.correct empty key (Nat.zero_le _) (by decide) i k [] [0,1,2]
    [.num key,.num 0,.ptr ⟨0,0⟩] rfl).2

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- One example execution, separate from the universal contracts. -/
theorem exampleMain : OutcomeOf program (.normal 23) :=
  Library.Execution.witness 2000 (by decide +kernel)

#print axioms lowerQuery
#print axioms countQuery
#print axioms lowerEmpty
#print axioms countEmpty
#print axioms exampleMain

end Demo
