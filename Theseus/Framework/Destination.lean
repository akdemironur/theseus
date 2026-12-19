import Theseus.Framework.StackExtension
import Theseus.Library.OneField

/-! A reserved automatic object with one pointer field, before construction.
The member address depends on the memory after argument evaluation.
Construction never assumes that the member immediately follows the root. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

structure Destination where
  cls : String
  localId : String
  fieldId : String
  destructor : String
  pointee : Ty
  root : Nat
  scope : Scope
  outer : List Scope

namespace Destination
open Library.OneField

variable (d : Destination)

def site (m : Memory) : Site := ⟨d.cls,d.localId,d.fieldId,d.root,m.blocks.size⟩
def loc : Addr := ⟨d.root,0⟩
def binding : Param := ⟨d.localId,.record d.cls,false⟩
def memberName : Param := ⟨d.fieldId,.ptr d.pointee,false⟩
def record : Record := {name := d.cls,fields := [d.memberName],dtor := some d.destructor}

def reserved : Block :=
  {storage := .auto, size := 1, ty := some (.record d.cls), fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some d.localId}

def placeholder : Block :=
  {storage := .member, phase := .reserved, ty := some (.ptr d.pointee), size := 1
   fill := .uninit, cells := ∅, position := some (d.root,0)}

def named : Scope :=
  {d.scope with names := (d.localId,d.loc) :: d.scope.names, owned := d.root :: d.scope.owned}

def registered := Memory.schedule d.named d.loc d.destructor

def provisional (m : Memory) (field : Block) : Memory :=
  ⟨(m.blocks.setIfInBounds d.root (some ((d.site m).header .constructing))).push (some field),
   m.scopes⟩

def start (m : Memory) := d.provisional m d.placeholder

def initialized (m : Memory) (v : Value) :=
  d.provisional m (member d.root 0 (.ptr d.pointee) v)

def published (m : Memory) (v : Value) (n : Nat) : Memory :=
  ⟨Object.holes ((m.blocks.setIfInBounds d.root (some ((d.site m).header .live))).push
    (some (member d.root 0 (.ptr d.pointee) v))) n,d.registered :: d.outer⟩

structure Reserved (m : Memory) : Prop where
  nz : d.root ≠ 0
  scopes : m.scopes = d.named :: d.outer
  present : m.blocks[d.root]? = some (some d.reserved)
  runtime : m.constantFloor = none

variable {d} {m : Memory} {j : Nat} {p : Program}

namespace Reserved

theorem bound (h : d.Reserved m) : d.root < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.present).choose

theorem keep (h : d.Reserved m) {a : Addr} {c : Block} {g : Nat} {t : Ty} {w : Value}
    (cell : Slot m a c g t .live w) (apart : a.block ≠ d.root) (v : Value) :
    d.Reserved (put m a c v) :=
  ⟨h.nz,h.scopes,by simp [put,apart,h.present],cell.runtime⟩

theorem header (h : d.Reserved m) (b : Block) :
    (d.provisional m b).blocks[d.root]? = some (some ((d.site m).header .constructing)) := by
  simp [provisional,Array.getElem?_push,h.bound,Nat.ne_of_lt h.bound]

theorem direct (h : d.Reserved m) :
    Direct (d.start m) d.loc ((d.site m).header .constructing) d.cls :=
  ⟨h.nz,h.header _,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,h.runtime⟩

theorem unchanged (_h : d.Reserved m) (lt : j < m.blocks.size) (apart : j ≠ d.root) :
    (d.start m).blocks[j]? = m.blocks[j]? := by
  simp [start,provisional,Array.getElem?_push,apart.symm,Nat.ne_of_lt lt]

theorem commute (h : d.Reserved m) {a : Addr} {c : Block} {g : Nat} {t : Ty} {w : Value}
    (cell : Slot m a c g t .live w) (apart : a.block ≠ d.root) (v : Value) :
    put (d.start m) a c v = d.start (put m a c v) := by
  have lt := (Array.getElem?_eq_some_iff.mp cell.present).choose
  have size : (put m a c v).blocks.size = m.blocks.size := by simp [put]
  have same : d.site (put m a c v) = d.site m := by simp only [site,size]
  unfold start provisional
  rw [same]
  simp only [put,Array.setIfInBounds_comm _ _ apart]
  simp (disch := omega) [Array.setIfInBounds,Array.set_push,h.bound,lt,Nat.lt_succ_of_lt lt]

theorem beginRecord (h : d.Reserved m) (ordinary : Memory.isBaseSlot d.memberName = false)
    (layout : Memory.layout p.records (p.records.length+1) d.record.fields =
      .ok ⟨8,8,[(0,8)]⟩) (room : m.blocks.size < 2^31) :
    m.beginRecord d.record.fields (some (.record d.cls)) p.records none none false (some d.loc) =
      .ok (d.start m,.loc d.loc) := by
  have elem : m.element d.loc = .ok d.reserved := by
    simp [Memory.element,Memory.storageAt,loc,h.nz,h.present,reserved]
  have storage : m.storageAt d.loc = .ok d.reserved := by
    simp [Memory.storageAt,loc,h.nz,h.present]
  have held : m.retainedMember? (some d.loc) = none := by
    simp [Memory.retainedMember?,loc,h.present,reserved]
  rw [Memory.beginRecord,held]
  simp only [Memory.record,h.scopes,Bind.bind,Except.bind,Pure.pure,Except.pure,layout,
    elem,storage,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have dest : (d.loc.index == 0 && d.reserved.phase == Phase.reserved &&
      d.reserved.ty == some (.record d.cls) && (d.reserved.storage == Storage.member ||
      d.named.owned.contains d.loc.block)) = true := by
    simp [loc,reserved,named]
    exact ⟨rfl,show (d.cls == d.cls) = true by simp⟩
  rw [ite_eq_left dest]
  have add : m.reserveMember (.ptr d.pointee) (d.root,0) 8 false =
      .ok (⟨m.blocks.push (some d.placeholder),m.scopes⟩,(d.site m).field) := by
    have limit : ¬ m.blocks.size ≥ 2^31 := by omega
    simp [Memory.reserveMember,Memory.reserve,limit]
    rfl
  unfold memberName at ordinary
  simp only [record,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show d.loc.block = d.root by rfl,
    memberName,add,ordinary,Bool.false_eq_true,↓reduceIte]
  simp [start,provisional,h.scopes,reserved,show (Storage.auto == Storage.auto) = true by rfl,
    Array.setIfInBounds,Array.set_push,h.bound,Nat.lt_succ_of_lt h.bound]
  rfl

end Reserved

theorem size (d : Destination) (m : Memory) :
    (d.start m).blocks.size = m.blocks.size + 1 := by simp [start,provisional]

end Destination
end Theseus.Framework
