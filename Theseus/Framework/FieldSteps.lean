import Theseus.Framework.ReceiverField
import Theseus.Library.PointerLocal
import Theseus.Framework.SelectionMode
import Theseus.Library.Dynamic.Delete
import Theseus.Logic.Changes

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
  {arg : Arg} {b c : Block} {g : Nat} {t : Ty} {v z : Value} {e : Expr}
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

/-! Run an ordinary direct noexcept method. The block proof supplies the
exact physical effect before private activation records are retired.
A read may depend on a local pointer that outlives a field update. -/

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
theorem saveField {ty : Ty} {u r l : Info}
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

/-! Physical deletion of a nullable base pointer to a plain allocation.
Allocation validity determines which machine step is allowed. Iris
ownership remains a separate requirement for changing the world. -/

open Logic Logic.Indexed Library.Method Library.Dynamic

def baseAddress : Option Nat → Addr
  | none => .null
  | some j => ⟨j,0⟩

def dropped (m : Memory) : Option Nat → Memory
  | none => m
  | some j => released m j

def Disposable (m : Memory) (array : Bool) (t : Ty) (n : Nat) (q : Option Nat) : Prop :=
  ∀ j, q = some j → ∃ b, Allocation m j b (.dynamic array) t n ∧ Plain b

variable {m out : Memory} {array : Bool} {t : Ty} {n j : Nat} {q : Option Nat}
  {cls : String} {a : Addr} {p : Program} {arg : Arg} {i : Info} {e : Expr}

theorem dropped_size (m : Memory) (q : Option Nat) :
    (dropped m q).blocks.size = m.blocks.size := by
  cases q
  · rfl
  · exact released_size _ _

theorem dropped_scopes (m : Memory) (q : Option Nat) :
    (dropped m q).scopes = m.scopes := by cases q <;> rfl

theorem dropped_runtime (rt : m.constantFloor = none) (q : Option Nat) :
    (dropped m q).constantFloor = none := by cases q <;> exact rt

theorem dropped_other (m : Memory) (diff : q ≠ some j) :
    (dropped m q).blocks[j]? = m.blocks[j]? := by
  cases q
  · rfl
  · exact released_other _ (fun eq => diff (congrArg some eq.symm))

namespace Disposable

theorem transport (ok : Disposable m array t n q)
    (same : ∀ j, q = some j → j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    Disposable out array t n q := by
  intro j eq
  obtain ⟨b,a,plain⟩ := ok j eq
  have lt := (Array.getElem?_eq_some_iff.mp a.present).choose
  exact ⟨b,{a with present := (same j eq lt).trans a.present},plain⟩

theorem expired (ok : Disposable m array t n q) (eq : q = some j) :
    (dropped m q).blocks[j]? = some none := by
  obtain ⟨_,a,_⟩ := ok j eq
  rw [eq]
  exact released_at a.present

theorem commute (ok : Disposable m array t n q) :
    dropped (body cls a arg m) q = body cls a arg (dropped m q) := by
  cases q with
  | none => rfl
  | some j =>
    obtain ⟨_,grant,_⟩ := ok j rfl
    have lt := (Array.getElem?_eq_some_iff.mp grant.present).choose
    have lt' : j < m.blocks.size + 1 := by omega
    have lt'' : j < m.blocks.size + 1 + 1 := by omega
    cases arg <;> simp [dropped,released,body,frame,Arg.attach,Memory.enter,
      Array.setIfInBounds,Array.set_push,lt,lt',lt'']

theorem eval (ok : Disposable m array t n q) (one : array = false → n = 1)
    (read : Eval p e m (.ptr (baseAddress q)) m) :
    Eval p (.deleteObj i array e) m .unit (dropped m q) := by
  cases q with
  | none => exact delete_null read
  | some j =>
    obtain ⟨_,alloc,plain⟩ := ok j rfl
    exact fun k vs => To.step rfl rfl ((read _ _).trans (free_typed alloc plain one))

theorem discard (ok : Disposable m array t n q) (one : array = false → n = 1)
    (read : Eval p e (body cls a arg m) (.ptr (baseAddress q)) (body cls a arg m)) :
    Exec p (.eval (.deleteObj i array e)) (body cls a arg m) (body cls a arg (dropped m q)) := by
  rw [← ok.commute]
  exact Exec.discard ((ok.transport (fun _ _ lt => Library.Method.prior lt)).eval one read)

end Disposable

theorem MethodBody.delete {d : Definition p} {ss : List Stmt} {cost : Nat} {v : Value}
    (ok : Disposable m array t n q) (one : array = false → n = 1)
    (read : Eval p e (body cls a arg m) (.ptr (baseAddress q)) (body cls a arg m))
    (tail : MethodBody d cls a arg .none ss (dropped m q) out v cost) :
    MethodBody d cls a arg .none (.eval (.deleteObj i array e) :: ss) m out v cost :=
  MethodBody.step (next := .none) (ok.discard one read) tail

namespace MethodBody

variable {p : Program} {d : Definition p} {m out : Memory} {i j k l r : Info}
  {a x addr : Addr} {cls key id : String} {arg : Arg} {ptr : PrivatePointer}
  {ss : List Stmt} {v w z : Value} {cost : Nat} {e : Expr}
  {t : Ty} {b c : Block} {g : Nat}

theorem returnField (slot : MemberSlot m a addr cls key b c g t w)
    (valid : arg.distinct) (ok : w ≠ .uninit) (result : w = v) :
    MethodBody d cls a arg .none [.ret (some (.cast r "LValueToRValue" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) key)))] m m v arg.cost :=
  result ▸ ret (slot.read (localPtr := .none) valid trivial ok)

theorem writeField (slot : MemberSlot m a addr cls key b c g t w)
    (valid : arg.distinct) (free : ptr.free)
    (rhs : Eval p e (ptr.memory (frame cls a arg m)) z (ptr.memory (frame cls a arg m)))
    (tail : MethodBody d cls a arg ptr ss (put m addr c z) out v cost) :
    MethodBody d cls a arg ptr (.eval (.binary r "=" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) key) e) :: ss) m out v cost :=
  step (next := ptr) (slot.write valid free rhs) tail

theorem nullValue {n : Int}
    (convert : castValue m i.ty "NullToPointer" (literal j n) = .ok (.ptr .null)) :
    Eval p (.cast i "NullToPointer" (.lit j n)) m (.ptr .null) m :=
  Eval.cast Eval.lit (by decide) convert

theorem inputPointer (runtime : m.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j id))
      (body cls a (.pointer id x) m) (.ptr x) (body cls a (.pointer id x) m) :=
  Library.Method.pointer runtime

end MethodBody

end Theseus.Framework
