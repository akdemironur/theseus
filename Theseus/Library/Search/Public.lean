import Theseus.Library.Search.Model

/-! Public names of the selected specializations. The spelling below
is checked against the declarations emitted by the native importer.
It is not an ABI theorem for other instantiations. -/
namespace Theseus.Library.Search

structure Template where
  kind : Scalar
  capacity : Nat
  deriving DecidableEq, Repr

namespace Template
variable (d : Template)

def elem := d.kind.ty
def ptr := Ty.ptr d.elem
def array := Ty.array d.elem d.capacity

def spelling := match d.kind with
  | .signed => "int"
  | .unsigned => "unsigned int"

def code := match d.kind with
  | .signed => "i"
  | .unsigned => "j"

def rangeName := "search::Range<" ++ d.spelling ++ ">"
def cls := "search::Cursor<" ++ d.spelling ++ ", " ++ toString d.capacity ++ ">"
def rangeTy := Ty.record d.rangeName
def cursorTy := Ty.record d.cls

def args := "I" ++ d.code ++ "Lj" ++ toString d.capacity ++ "EE"
def opRead := "_ZNK6search6Cursor" ++ d.args ++ "deEv"
def opInc := "_ZN6search6Cursor" ++ d.args ++ "ppEv"
def opEq := "_ZNK6search6Cursor" ++ d.args ++ "eqERKS1_"
def opNe := "_ZNK6search6Cursor" ++ d.args ++ "neERKS1_"

def fn (mode : Mode) :=
  "_ZN6search" ++ (match mode with
   | .raw => "13pointer_index"
   | .object => "12cursor_index") ++ d.args ++ "EjRAT0__T_RKNS_5RangeIS1_EE"

def firstField := "field:" ++ d.rangeName ++ "/first"
def lastField := "field:" ++ d.rangeName ++ "/last"
def keyField := "field:" ++ d.rangeName ++ "/key"
def posField := "field:" ++ d.cls ++ "/pos"

end Template

inductive Selection where
  | int2 | int4 | uint2 | uint4
  deriving DecidableEq, Repr

def Selection.template : Selection → Template
  | .int2 => ⟨.signed,2⟩
  | .int4 => ⟨.signed,4⟩
  | .uint2 => ⟨.unsigned,2⟩
  | .uint4 => ⟨.unsigned,4⟩

theorem Selection.distinct (a b : Selection) (m n : Mode)
    (diff : a ≠ b ∨ m ≠ n) :
    a.template.fn m ≠ b.template.fn n := by
  cases a <;> cases b <;> cases m <;> cases n <;> first | decide | exact (by simp at diff)

end Theseus.Library.Search
