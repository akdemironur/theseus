import Theseus.Framework.Shift
import Theseus.Framework.SelectionMode
import A
import B
import AB
import BA

/-! Bind the two operations independently of any provider proof. -/
namespace ShiftTest
open Theseus Theseus.Framework Theseus.Framework.Transport

def aOriginal := cpp_select%
  (select Pair.a_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def aShifted := cpp_select%
  (select Pair.ba_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def aField := cpp_select% (field Pair.a_declarations "Accumulator" "value")
def aMapped := cpp_select% (field Pair.ba_declarations "Accumulator" "value")
def bOriginal := cpp_select%
  (select Pair.b_declarations (.destructor "OwnerCell") (some "void () noexcept"))
def bShifted := cpp_select%
  (select Pair.ab_declarations (.destructor "OwnerCell") (some "void () noexcept"))
def bField := cpp_select% (field Pair.b_declarations "OwnerCell" "ptr")
def bMapped := cpp_select% (field Pair.ab_declarations "OwnerCell" "ptr")

def a : Shift := ⟨aField.layout.owner,aField.field.id,aMapped.field.id⟩
def b : Shift := ⟨bField.layout.owner,bField.field.id,bMapped.field.id⟩
def advance : Method := ⟨Binding.read Pair.a aOriginal.key,aOriginal.fn.result,
  aOriginal.fn.body,aShifted.fn.body,aField.layout.record⟩
def destroy : Method := ⟨Binding.read Pair.b bOriginal.key,bOriginal.fn.result,
  bOriginal.fn.body,bShifted.fn.body,bField.layout.record⟩

theorem mapA : a.Checked Pair.a Pair.ba advance 0 1 1 6 :=
  ⟨⟨Binding.fresh _ _,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,⟨.int,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

theorem mapB : b.Checked Pair.b Pair.ab destroy 0 1 3 15 :=
  ⟨⟨Binding.fresh _ _,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,⟨.ptr .int,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

theorem bothMoved : a.old ≠ a.new ∧ b.old ≠ b.new ∧
    aOriginal.signature = aShifted.signature ∧ bOriginal.signature = bShifted.signature :=
  ⟨by decide,by decide,rfl,rfl⟩

theorem distinctOwners : a.owner ≠ b.owner ∧ a.new ≠ b.new := by decide

theorem rejectUnshifted : ¬ Realization ({a with new := a.old} : Shift).action Pair.a Pair.ba advance := by
  intro bad
  have mismatch := congrArg (fun r => (r.head?.bind fun x => x.fields.head?).map Param.id)
    bad.shifted
  exact bothMoved.1 (Option.some.inj mismatch.symm)

theorem rejectDroppedCleanup :
    ¬ Realization b.action Pair.b Pair.ab {destroy with mapped := .skip} := by
  intro bad
  have wrong : Instr.exec destroy.mapped = .exec .skip := mapB.body.symm.trans bad.body
  cases wrong

#print axioms mapA
#print axioms mapB
#print axioms bothMoved
#print axioms rejectUnshifted
#print axioms rejectDroppedCleanup
end ShiftTest
