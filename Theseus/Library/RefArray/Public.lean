import Theseus.Syntax

/-! A reference array holds a sequence of handles into client-owned
objects. The same object may appear in several slots. The storage
contract is exclusive over slots and does not duplicate the handles'
pointee permissions. -/
namespace Theseus.Library.RefArray

structure TypeName where
  type : Ty
  spelling : String
  code : String

structure Template extends TypeName where
  capacity : Nat
  field : String

namespace Template
variable (d : Template)
def ptr := Ty.ptr d.type
def dataTy := Ty.ptr d.ptr
def cls := "borrowed::RefArray<" ++ d.spelling ++ ", " ++ toString d.capacity ++ ">"
def ty := Ty.record d.cls
def args := "I" ++ d.code ++ "Li" ++ toString d.capacity ++ "EE"
def sizeFn := "_ZNK8borrowed8RefArray" ++ d.args ++ "4sizeEv"
def atFn := "_ZNK8borrowed8RefArray" ++ d.args ++ "2atEi"
def slotFn := "_ZN8borrowed8RefArray" ++ d.args ++ "4slotEi"
def exchangeFn := "_ZN8borrowed13exchange_ends" ++ d.args ++ "EvRNS_8RefArrayIT_XT0_EEE"
def record : Record := {name := d.cls, fields := [⟨d.field,d.dataTy,false⟩]}

end Template

def number : TypeName := ⟨.int,"int","i"⟩
def tracked : TypeName := ⟨.record "Tracked","Tracked","7Tracked"⟩

inductive Selection where
  | int2 | int4 | tracked2 | tracked4
  deriving DecidableEq

def Selection.template : Selection → Template
  | .int2 => ⟨number,2,"d36"⟩
  | .int4 => ⟨number,4,"d39"⟩
  | .tracked2 => ⟨tracked,2,"d42"⟩
  | .tracked4 => ⟨tracked,4,"d45"⟩

theorem Selection.distinct (a b : Selection) (diff : a ≠ b) :
    a.template.exchangeFn ≠ b.template.exchangeFn ∧ a.template.cls ≠ b.template.cls ∧
    a.template.atFn ≠ b.template.atFn ∧ a.template.sizeFn ≠ b.template.sizeFn ∧
    a.template.slotFn ≠ b.template.slotFn := by
  cases a <;> cases b <;> first | decide | exact (diff rfl).elim

theorem Selection.capacity (a : Selection) :
    a.template.capacity = 2 ∨ a.template.capacity = 4 := by cases a <;> decide

end Theseus.Library.RefArray
