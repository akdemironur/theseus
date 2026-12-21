import EqualA
import EqualStep
import EqualRefuse
import AccumulatorBindings

/-! Fresh native selection. The main translations and source plans agree
exactly with A even though their linked method bodies have changed. -/
namespace Accumulator.Client.Capacity
open Theseus Native

def one := cpp_select% (query Pair.equalStep_declarations)
def two := cpp_select% (query Pair.equalRefuse_declarations)

theorem oneChecked : Checked Pair.equalA one := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl

theorem twoChecked : Checked Pair.equalA two := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl

def oneRoot := oneChecked.root ``Pair.equalStep
def twoRoot := twoChecked.root ``Pair.equalRefuse

theorem same :
    one.names = stepA.names ∧ two.names = refuseA.names ∧
    one.plan = stepA.plan ∧ two.plan = refuseA.plan ∧
    one.main.fn = stepA.main.fn ∧ two.main.fn = refuseA.main.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stepOpen : ClientAt one 4 2 :=
  fun spec life room => step oneChecked.entry rfl rfl spec life room

theorem refuseOpen : ClientAt two 10 3 :=
  fun spec life room => refuse twoChecked.entry rfl rfl spec life room

#print axioms oneChecked
#print axioms twoChecked
#print axioms oneRoot
#print axioms twoRoot
#print axioms same
#print axioms stepOpen
#print axioms refuseOpen
end Accumulator.Client.Capacity
