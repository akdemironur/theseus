import ReuseReset
import Theseus.Library.TwoFields

/-! The OwnerCell representation with an integer tag before the pointer.
    The caller's tag is a parameter. Only the retiring local is born with zero. -/
namespace OwnerReset.Wide
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed

def cls := "OwnerCell"
def tagId := "d1"
def ptrId := "d2"
def intField : Param := ⟨tagId,.int,false⟩
def ptrField : Param := ⟨ptrId,.ptr .int,false⟩
def layout : Record := {name := cls, fields := [intField,ptrField], dtor := some OwnerDestroy.dropB.call.key}

structure Site where
  id : String
  root : Nat
  tag : Int

namespace Site

def loc (s : Site) : Addr := ⟨s.root,0⟩
def member (s : Site) := s.root+2
def field (s : Site) : Addr := ⟨s.member,0⟩
def mark (s : Site) : Addr := ⟨s.root+1,0⟩
def header (s : Site) (phase : Phase := .live) : Block :=
  {storage := .auto, size := 1, ty := some (.record cls), fill := .uninit, cells := ∅
   localDecl := some s.id, phase, recordBytes := 16,
   fields := [⟨tagId,false,some s.mark,0⟩,⟨ptrId,false,some s.field,8⟩]}
def block (s : Site) (v : Value) := OneField.member s.root 8 (.ptr .int) v
def image (s : Site) (q : Unique.Point) := s.block (Unique.ptr q)
def flag (s : Site) := OneField.member s.root 0 .int (.num s.tag)
def ownsBlock (s : Site) (j : Nat) := j = s.root ∨ j = s.member ∨ j = s.root+1

end Site

structure Supports (m : Memory) (s : Site) (q : Unique.Point) : Prop where
  nz : s.root ≠ 0
  header : m.blocks[s.root]? = some (some (s.header .live))
  tag : Slot m s.mark s.flag 0 .int .live (.num s.tag)
  member : ∃ v, m.blocks[s.member]? = some (some (s.block v))
  target : Unique.Target m q

structure Ready (m : Memory) (s : Site) (q : Unique.Point) : Prop where
  nz : s.root ≠ 0
  header : m.blocks[s.root]? = some (some (s.header .live))
  tag : Slot m s.mark s.flag 0 .int .live (.num s.tag)
  field : Slot m s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q)
  target : Unique.Target m q

variable {m out : Memory} {s : Site} {q r : Unique.Point} {j cost : Nat}

theorem Ready.bound (h : Ready m s q) : s.member < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.field.present).choose

theorem Ready.before (_h : Ready m s q) : s.root < s.member := by
  unfold Site.member
  omega

theorem Ready.outside (h : Ready m s q) (eq : q = some j) : ¬ s.ownsBlock j := by
  subst q
  obtain ⟨b,a,_⟩ := h.target
  rintro (rfl|rfl|rfl)
  · cases Option.some.inj (Option.some.inj (h.header.symm.trans a.present))
    cases a.storage
  · cases Option.some.inj (Option.some.inj (h.field.present.symm.trans a.present))
    cases a.storage
  · cases Option.some.inj (Option.some.inj (h.tag.present.symm.trans a.present))
    cases a.storage

theorem Ready.supports (h : Ready m s q) : Supports m s q :=
  ⟨h.nz,h.header,h.tag,⟨_,h.field.present⟩,h.target⟩

theorem direct (h : Ready m s q) : Method.Direct m s.loc (s.header .live) cls :=
  ⟨h.nz,h.header,Nat.zero_lt_succ 0,rfl,.inl rfl,rfl,rfl,rfl,h.field.runtime⟩

def set (m : Memory) (s : Site) (q r : Unique.Point) :=
  put m s.field (s.image q) (Unique.ptr r)

def output (m : Memory) (s : Site) (q r : Unique.Point) (cost : Nat) :=
  Method.padded (set (Unique.dispose m q) s q r) cost

theorem disposedSlot (h : Ready m s q) :
    Slot (Unique.dispose m q) s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
  h.field.transport (Unique.dispose_other _ (fun eq => h.outside eq (.inr (.inl rfl))))
    (Unique.dispose_runtime h.field.runtime q)

theorem effect (h : Ready m s q) (r : Unique.Point) (cost : Nat) :
    Unique.Post m (output m s q r cost) cost (· = s.member) q :=
  Unique.after_dispose h.target (fun _ w eq => h.outside eq (.inr (.inl w)))
    (by
      simpa only [Nat.zero_add,output,Method.padded,set] using
        (Changes.write (W := (· = s.member)) (disposedSlot h) (Unique.ptr r) rfl).trans
          (Changes.holes _ cost _))

theorem tagPreserved (h : Ready m s q) (post : Unique.Post m out cost (· = s.member) q) :
    out.blocks[s.root+1]? = m.blocks[s.root+1]? :=
  post.other _ (Nat.lt_of_succ_lt h.bound) (Nat.ne_of_lt (Nat.lt_succ_self _))
    (fun eq => h.outside eq (.inr (.inr rfl)))

theorem ready (h : Ready m s q) (incoming : Unique.Target m r)
    (apart : ∀ j, q = some j → r ≠ some j) (cost : Nat) :
    Ready (output m s q r cost) s r := by
  have post := effect h r cost
  have cell : Slot (set (Unique.dispose m q) s q r) s.field
      (s.image r) 0 (.ptr .int) .live (Unique.ptr r) := (disposedSlot h).after (Unique.ptr_shape r)
  have lt := h.bound
  have before := h.before
  refine ⟨h.nz,?_,h.tag.transport (tagPreserved h post) cell.runtime,
    cell.transport ?_ cell.runtime,incoming.transport ?_⟩
  · exact (post.other _ (by omega) (Nat.ne_of_lt before)
      (fun eq => h.outside eq (.inl rfl))).trans h.header
  · exact Object.holes_at (Array.getElem?_eq_some_iff.mp cell.present).choose cost
  · intro j eq valid
    subst r
    have disjoint : j ≠ s.member := by
      intro same
      subst j
      obtain ⟨b,alloc,_⟩ := incoming
      cases Option.some.inj (Option.some.inj (h.field.present.symm.trans alloc.present))
      cases alloc.storage
    exact post.other _ valid disjoint (fun old => apart _ old rfl)

#print axioms effect
#print axioms tagPreserved
#print axioms ready
end OwnerReset.Wide
