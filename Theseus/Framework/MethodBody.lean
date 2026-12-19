import Theseus.Framework.MemberSlot
import Theseus.Framework.SelectionMode

/-! Run an ordinary direct noexcept method. The block proof supplies the
exact physical effect before private activation records are retired.
A read may depend on a local pointer that outlives a field update. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

def MethodBody (d : Definition p) (cls : String) (a : Addr) (arg : Arg) (ptr : PrivatePointer)
    (ss : List Stmt) (m out : Memory) (value : Value) (cost : Nat) :=
  ∀ k vs, To p
    (.live (ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k) vs
      (ptr.memory (frame cls a arg m)))
    (.live k (value :: vs) (padded out cost))

namespace MethodBody
variable {p : Program} {d : Definition p} {m out mid : Memory} {i j : Info}
  {a x addr : Addr} {cls key id : String} {arg : Arg} {ptr next : PrivatePointer}
  {s : Stmt} {ss : List Stmt} {v z : Value} {cost : Nat} {e : Expr}
  {t : Ty} {order : List Nat} {args vs : Stack} {k : Code} {b c : Block} {g : Nat}

theorem enter (d : Definition p) (arg : Arg) (root : Direct m a b cls)
    (shape : d.fn = ⟨d.key, ⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      d.fn.result,.seq [.block ss],true⟩) (plain : isVirtual d.key = false)
    (active : b.phase = .live ∨ b.phase = .destroying) (valid : arg.valid m)
    (gathered : gather order args = (.ptr a :: arg.values,vs))
    (ordinary : dispatchPhase m (.loc a) k = .loc a)
    (room : m.blocks.size + arg.cost ≤ 2^31)
    (exec : MethodBody d cls a arg .none ss m out v cost) :
    To p (.live (.invoke i d.key order :: k) args m)
      (.live k (v :: vs) (padded out cost)) := by
  have defn := d.found
  rw [shape] at defn
  refine (enter_checked (arg := arg) plain defn ordinary root.runtime room valid
    root.mostDerived (root.checkCall active) root.recordName gathered).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans (exec _ _))

theorem step
    (run : Exec p s (ptr.memory (frame cls a arg m)) (next.memory (frame cls a arg mid)))
    (tail : MethodBody d cls a arg next ss mid out v cost) :
    MethodBody d cls a arg ptr (s :: ss) m out v cost :=
  fun _ _ => (run _ _).trans (tail _ _)

theorem ret (read : Eval p e (body cls a arg m) v (body cls a arg m)) :
    MethodBody d cls a arg .none [.ret (some e)] m m v arg.cost := by
  intro k vs
  refine (Arguments.ret read).trans ((Arguments.jumpScope rfl).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs) (frame cls a arg m)) rfl rfl ?_
  exact Library.Method.leave.trans (Segment.one rfl rfl)

theorem fall (result : d.fn.result = .void) (helper : d.key ≠ "main") :
    MethodBody d cls a arg .none [] m m .unit arg.cost := by
  intro k vs
  refine (To.leave rfl).trans ?_
  rw [result]
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (frame cls a arg m)) ?_ rfl ?_
  · change [fallthrough d.key .void (.barrier :: k) vs (frame cls a arg m)] = _
    simp [fallthrough,helper]
    rfl
  exact Library.Method.leave.trans (Segment.one rfl rfl)

open Library.PointerLocal

theorem save {cast : String}
    (room : m.blocks.size + arg.cost < 2^31)
    (read : Eval p (.cast i cast e) (place (frame cls a arg m) id (reserved id t)) (.ptr x)
      (place (frame cls a arg m) id (reserved id t)))
    (tail : MethodBody d cls a arg (.saved id t x) ss m out v cost) :
    MethodBody d cls a arg .none (.seq [.decl ⟨id,.ptr t,false⟩ (.cast i cast e)] :: ss)
      m out v cost := by
  refine step (next := .saved id t x) ?_ tail
  apply Library.PointerLocal.declare _ _ read
  · rwa [MemberSlot.frameSize]
  · rw [MemberSlot.frameSize]
    cases arg <;> simp [Arg.cost]

theorem retSaved (one : arg.cost = 1)
    (read : Eval p e (place (frame cls a arg m) id (filled id t x)) v
      (place (frame cls a arg m) id (filled id t x))) :
    MethodBody d cls a arg (.saved id t x) [.ret (some e)] m m v 2 := by
  intro k vs
  refine (Arguments.ret read).trans ((Arguments.jumpScope ?_).trans ?_)
  · simp [Memory.actions,place,Memory.interleaveExits]
  rw [Library.PointerLocal.leave]
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (padded (frame cls a arg m) 1)) rfl rfl ?_
  exact (Library.Method.leave_padded one 1).trans (Segment.one rfl rfl)

/-- Obtain a field value in the scope *after* reserving pointer storage.
The proof requires both names to leave the receiver binding visible. -/
theorem saveField {u r l : Info}
    (slot : MemberSlot m a addr cls key b c g t (.ptr x)) (valid : arg.distinct)
    (free : id ≠ "this") (room : m.blocks.size + arg.cost < 2^31)
    (tail : MethodBody d cls a arg (.saved id ty x) ss m out v cost) :
    MethodBody d cls a arg .none (.seq [.decl ⟨id,.ptr ty,false⟩
      (.cast u "LValueToRValue" (.member i (.unary j "*" false
        (.cast r "LValueToRValue" (.var l "this"))) key))] :: ss) m out v cost := by
  apply save room _ tail
  have old : Slot (frame cls a arg m) addr c g t .live (.ptr x) :=
    slot.cell.transport (Library.Method.prior (Array.getElem?_eq_some_iff.mp slot.cell.present).choose)
      (by simpa [frame,scope,Memory.constantFloor,List.findSome?] using slot.cell.runtime)
  exact (slot.inScope valid free).read (Library.PointerLocal.slot _ _ old) (by intro eq; cases eq)

theorem savedValue (runtime : m.constantFloor = none) (one : arg.cost = 1) :
    MethodBody d cls a arg (.saved id t x) [.ret (some (.cast i "LValueToRValue" (.var j id)))]
      m m (.ptr x) 2 := by
  refine retSaved one (Library.PointerLocal.read ?_ ?_)
  · rw [MemberSlot.frameSize,one]; omega
  · simpa [frame,scope,Memory.constantFloor,List.findSome?] using runtime

end MethodBody
end Theseus.Framework
