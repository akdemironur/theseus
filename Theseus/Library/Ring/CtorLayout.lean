import Theseus.Library.Ring.CtorArgument
import Theseus.Library.Initializer

/-! The constructor footprint, including the default argument temporary
and the separate empty member that overlaps the data pointer. Stage k
has initialized the first k members in declaration order. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

inductive Field where
  | data | used | limit | front
  deriving DecidableEq

namespace Field

def id : Field → String
  | .data => dataId | .used => sizeId | .limit => capacityId | .front => headId

def number : Field → Nat
  | .data => 1 | .used => 2 | .limit => 3 | .front => 4

def offset (u : Field) : Nat := (u.number - 1) * 8

def ty : Field → Ty
  | .data => .ptr .int | _ => .ulong

def addr (u : Field) (f : Fresh) : Addr := f.atSlot (u.number + 1)
def binding (u : Field) (f : Fresh) : Member := ⟨u.id,false,some (u.addr f),u.offset⟩

def value (u : Field) (f : Fresh) (n : Nat) : Value :=
  match u with
  | .data => .ptr f.base
  | .limit => .num n
  | _ => .num 0

def pending (u : Field) (f : Fresh) : Block :=
  {storage := .member,phase := .reserved,ty := some u.ty,size := 1,
   fill := .uninit,cells := ∅,position := some (f.bs.size,u.offset)}

def block (u : Field) (f : Fresh) (n : Nat) : Block :=
  {u.pending f with phase := .live,cells := (∅ : Std.TreeMap Nat Value).insert 0 (u.value f n)}

def stage (u : Field) (f : Fresh) (n k : Nat) : Block :=
  if u.number ≤ k then u.block f n else u.pending f

theorem bounded (u : Field) : 1 ≤ u.number ∧ u.number ≤ 4 := by cases u <;> decide

theorem typed (u : Field) (f : Fresh) (n : Nat) : Shape u.ty (u.value f n) := by
  cases u <;> trivial

end Field

namespace Fresh
variable (f : Fresh) (n : Nat)

def header (phase : Phase) : Block :=
  {f.reserved with
    phase,recordBytes := 32
    fields := [Field.data.binding f,Field.used.binding f,Field.limit.binding f,
      Field.front.binding f,⟨popperId,false,some f.site.popper,0⟩]}

def popper (phase : Phase) (adopted : Bool) : Block :=
  {storage := .member,phase,ty := some (.record popperName),size := 1,
   fill := .uninit,cells := ∅,position := some (f.bs.size,0),
   recordBytes := if phase == .reserved then 0 else 1,
   destructor := if adopted then some "" else none}

def objects (root : Block) (tmp : Option Block) (k : Nat) (pop : Block) : Object.StorageMap :=
  ((((((f.bs.push (some root)).push tmp).push (some (Field.data.stage f n k))).push
    (some (Field.used.stage f n k))).push (some (Field.limit.stage f n k))).push
      (some (Field.front.stage f n k))).push (some pop)

def building (k : Nat) (pop : Block) : Object.StorageMap :=
  f.objects n (f.header .constructing) (some (temporary .live)) k pop

def started : Memory :=
  ⟨f.building 0 0 (f.popper .reserved false),f.registered :: f.sc :: f.rest⟩

def receiver := Method.self ringName f.site.loc
def beginArg := Method.param (.ptr .int) (.ptr f.base)
def endArg := Method.param (.ptr .int) (.ptr (advance f.base n))

def paramScope : Scope :=
  {names := [("d8",f.atSlot 1),("d7",f.atSlot 9),("d6",f.atSlot 8),("this",f.atSlot 7)],
   owned := [f.bs.size+9,f.bs.size+8,f.bs.size+7]}

def during (k : Nat) (pop : Block) (sc : Scope) : Memory :=
  ⟨(((f.building n k pop).push (some f.receiver)).push (some f.beginArg)).push
      (some (f.endArg n)),
   sc :: f.registered :: f.sc :: f.rest⟩

def stage (k : Nat) : Memory :=
  f.during n k (if k < 5 then f.popper .reserved false else f.popper .live true) f.paramScope

def allocated (phase : Phase) (tmp : Option Block) : Object.StorageMap :=
  (((f.objects n (f.header phase) tmp 5 (f.popper .live true)).push none).push none).push none

def completed : Memory :=
  ⟨f.allocated n .constructing (some (temporary .live)),f.registered :: f.sc :: f.rest⟩

def after : Memory := ⟨f.allocated n .live none,f.scheduled :: f.rest⟩

theorem constructed : Constructed f (f.after n) := by
  refine ⟨rfl,by simp [after,allocated,objects],?_,?_,?_⟩
  · intro j lt
    simp (disch := omega) only [ite_eq_right,after,allocated,objects,Array.getElem?_push,Array.size_push]
    try rfl
  · simp (disch := omega) only [ite_eq_right,after,allocated,objects,Array.getElem?_push,Array.size_push]
    try rfl
  · intro j lo hi
    simp (disch := omega) only [ite_eq_right,after,allocated,objects,Array.getElem?_push,Array.size_push] at hi ⊢
    repeat' first | rfl | omega | split

theorem after_root : (f.after n).blocks[f.bs.size]? = some (some (f.header .live)) := by
  simp (disch := omega) only [ite_eq_right,after,allocated,objects,Array.getElem?_push,Array.size_push]
  try rfl

theorem after_field (u : Field) :
    (f.after n).blocks[(u.addr f).block]? = some (some (u.block f n)) := by
  cases u <;> simp (disch := omega) only [ite_eq_right,after,allocated,objects,Field.addr,atSlot,Field.number,
    Array.getElem?_push,Array.size_push]
  all_goals try rfl

theorem after_popper : (f.after n).blocks[f.bs.size+6]? = some (some (f.popper .live true)) := by
  simp (disch := omega) only [ite_eq_right,after,allocated,objects,Array.getElem?_push,Array.size_push]
  try rfl

end Fresh
end Theseus.Library.Ring
