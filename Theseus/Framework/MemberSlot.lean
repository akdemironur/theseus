import Theseus.Framework.ReceiverField
import Theseus.Library.PointerLocal

/-! Runtime evidence for a field of a direct receiver, before calling
a method. The parameter and private-pointer rules transport this evidence
through a fresh frame while keeping the identities of all prior slots. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

structure MemberSlot (m : Memory) (root field : Addr) (cls key : String)
    (b c : Block) (g : Nat) (t : Ty) (v : Value) : Prop where
  direct : Direct m root b cls
  binding : ∃ f, b.fields.find? (·.id == key) = some f ∧ f.binding = some field
  cell : Slot m field c g t .live v

inductive PrivatePointer where
  | none
  | saved (id : String) (t : Ty) (a : Addr)

open Library.PointerLocal

def PrivatePointer.memory (m : Memory) : PrivatePointer → Memory
  | .none => m.enter
  | .saved id t a => place m id (filled id t a)

def PrivatePointer.free : PrivatePointer → Prop
  | .none => True
  | .saved id _ _ => id ≠ "this"

variable {m out : Memory} {a d x : Addr} {id cls key : String} {p : Program}
  {arg : Arg} {b c : Block} {g : Nat} {t ty : Ty} {v z : Value} {e : Expr}
  {i j k l r : Info} {localPtr : PrivatePointer}

theorem PrivatePointer.slot (h : Slot m d c g t .live v) (u : PrivatePointer) :
    Slot (u.memory (frame cls a arg m)) d c g t .live v := by
  cases u with
  | none => exact Library.Method.slot h
  | saved id t a =>
    apply Library.PointerLocal.slot
    exact h.transport (Library.Method.prior (Array.getElem?_eq_some_iff.mp h.present).choose)
      (by simpa [frame,scope,Memory.constantFloor,List.findSome?] using h.runtime)

theorem PrivatePointer.commute (h : Slot m d c g t .live v) (u : PrivatePointer) :
    put (u.memory (frame cls a arg m)) d c z = u.memory (frame cls a arg (put m d c z)) := by
  cases u with
  | none => exact put_body h
  | saved id t a' =>
    have prev : Slot (frame cls a arg m) d c g _ .live v :=
      h.transport (Library.Method.prior (Array.getElem?_eq_some_iff.mp h.present).choose)
        (by simpa [frame,scope,Memory.constantFloor,List.findSome?] using h.runtime)
    have reposition : put (frame cls a arg m) d c z = frame cls a arg (put m d c z) := by
      have eq := congrArg Memory.blocks (put_body (cls := cls) (a := a) (arg := arg) (z := z) h)
      unfold put frame
      congr 1
      simp
    exact (Library.PointerLocal.commute id (filled id t a') z prev).trans (congrArg (fun m => place m id (filled id t a')) reposition)

namespace MemberSlot

theorem transport (h : MemberSlot m a d cls key b c g t v)
    (same : ∀ j, j < m.blocks.size → (j = a.block ∨ j = d.block) → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : MemberSlot out a d cls key b c g t v :=
  ⟨h.direct.transport (same _ (Array.getElem?_eq_some_iff.mp h.direct.present).choose (.inl rfl)) rt,
    h.binding, h.cell.transport (same _ (Array.getElem?_eq_some_iff.mp h.cell.present).choose (.inr rfl)) rt⟩

theorem project (h : MemberSlot m a d cls key b c g t v)
    (valid : arg.distinct) : ReceiverField (body cls a arg m) a d key := by
  obtain ⟨_,found,bind⟩ := h.binding
  exact ReceiverField.inside h.direct found bind valid

theorem frameSize (cls : String) (a : Addr) (arg : Arg) (m : Memory) :
    (frame cls a arg m).blocks.size = m.blocks.size + arg.cost := by
  cases arg <;> simp [frame,Arg.attach,Arg.cost]

theorem inScope (h : MemberSlot m a d cls key b c g t v) {block : Block}
    (valid : arg.distinct) (free : id ≠ "this") :
    ReceiverField (place (frame cls a arg m) id block) a d key := by
  have extended : MemberSlot (place (frame cls a arg m) id block) a d cls key b c g t v := by
    refine h.transport ?_ (Library.PointerLocal.runtime _ _
      (by simpa [frame,scope,Memory.constantFloor,List.findSome?] using h.direct.runtime))
    intro j lt _
    exact (Library.PointerLocal.prior _ _ (by rw [frameSize]; omega)).trans
      (Library.Method.prior lt)
  obtain ⟨f,found,bind⟩ := h.binding
  apply ReceiverField.ofDirect extended.direct found bind
  have old : m.blocks.size ≠ 0 := by
    have := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
    omega
  let mem := place (frame cls a arg m) id block
  refine ⟨⟨m.blocks.size,0⟩,?_,?_⟩
  · cases arg <;> simp only [Arg.distinct] at valid
    all_goals
      simp [place,frame,scope,Arg.names,Memory.lookup,List.findSome?,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm free)]
      try simp [beq_eq_false_iff_ne.mpr (Ne.symm valid)]
      try rfl
  · have pres : mem.blocks[m.blocks.size]? = some (some (Library.Method.self cls a)) := by
      have bound : m.blocks.size < (frame cls a arg m).blocks.size := by
        rw [frameSize]; cases arg <;> simp [Arg.cost]
      exact (Library.PointerLocal.prior _ _ bound).trans (by cases arg <;>
        simp [frame,Arg.attach,Array.getElem?_push])
    change mem.load (.loc ⟨m.blocks.size,0⟩) = _
    simp only [Memory.load,Memory.element,Memory.storageAt,old,pres,↓reduceIte]
    rfl

theorem inside (h : MemberSlot m a d cls key b c g t v) (valid : arg.distinct)
    (free : localPtr.free) : ReceiverField (localPtr.memory (frame cls a arg m)) a d key := by
  cases localPtr with
  | none => exact h.project valid
  | saved => exact h.inScope valid free

theorem read (h : MemberSlot m a d cls key b c g t v)
    (valid : arg.distinct) (free : localPtr.free) (ok : v ≠ .uninit) :
    Eval p (.cast r "LValueToRValue" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) key))
      (localPtr.memory (frame cls a arg m)) v (localPtr.memory (frame cls a arg m)) :=
  (h.inside valid free).read (localPtr.slot h.cell) ok

theorem write (h : MemberSlot m a d cls key b c g t v)
    (valid : arg.distinct) (free : localPtr.free)
    (rhs : Eval p e (localPtr.memory (frame cls a arg m)) z (localPtr.memory (frame cls a arg m))) :
    Exec p (.eval (.binary r "=" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) key) e))
      (localPtr.memory (frame cls a arg m)) (localPtr.memory (frame cls a arg (put m d c z))) := by
  rw [← localPtr.commute h.cell]
  exact (h.inside valid free).write (localPtr.slot h.cell) rhs

end MemberSlot
end Theseus.Framework
