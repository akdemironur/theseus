import LagFresh

namespace Transfer.Fresh
open Theseus Logic Logic.Indexed Framework Library Library.Method Library.PointerLocal
variable {m out : Memory} {p : Program} {i j u l r : Info} {a d : Addr} {b c : Block} {x : Int}
  {id input cls key : String} {t : Ty} {v w : Value} {g : Nat} {q : Option Nat}
  {e : Expr} {k : Code} {vs : Stack}

def Receiver (m : Memory) (cls : String) (a : Addr) : Prop :=
  ∃ z, m.lookup "this" = .ok (.loc z) ∧
       Slot m z (self cls a) 0 (.ptr (.record cls)) .live (.ptr a)

theorem Receiver.base (nz : m.blocks.size ≠ 0) (time : m.constantFloor = none) (ne : input ≠ "this") :
    Receiver (Fresh.base m cls a input x) cls a := by
  refine ⟨_,?_,selfSlot nz time⟩
  simp [Fresh.base,frame,scope,Arg.names,Memory.lookup,List.lookup,
    beq_eq_false_iff_ne.mpr (Ne.symm ne)]
  rfl

theorem Receiver.enter (h : Receiver m cls a) : Receiver m.enter cls a := by
  obtain ⟨z,name,here⟩ := h
  exact ⟨z,name,here.transport rfl here.runtime⟩

theorem project (h : MemberSlot m a d cls key b c g t v)
    (rcv : Receiver m cls a) (free : id ≠ "this") :
    ReceiverField (memory m id x) a d key := by
  obtain ⟨z,name,here⟩ := rcv
  obtain ⟨f,found,bind⟩ := h.binding
  have on := h.transport (fun _ lt _ => prior id x lt) (rt _ _ h.direct.runtime)
  refine ReceiverField.ofDirect on.direct found bind ⟨z,?_,(slot here).load (by intro eq; cases eq)⟩
  simpa [memory,pushed,Dynamic.install,place,Memory.lookup,List.lookup,List.findSome?,
    beq_eq_false_iff_ne.mpr (Ne.symm free)] using name

theorem assign (h : MemberSlot m a d cls key b c g t v)
    (rcv : Receiver m cls a) (free : id ≠ "this")
    (rhs : Eval p e (memory m id x) w (memory m id x)) :
    Exec p (.eval (.binary r "=" (.member i (.unary j "*" false
      (.cast u "LValueToRValue" (.var l "this"))) key) e))
      (memory m id x) (memory (put m d c w) id x) := by
  rw [← commute h.cell]
  exact (project h rcv free).write (slot h.cell) rhs

theorem keep (h : MemberSlot m a d cls key b c g t v) :
    MemberSlot (base m cls a input x) a d cls key b c g t v :=
  h.transport (fun _ lt _ => Library.Method.prior lt) (Library.Method.runtime (cls := cls) (a := a) (arg := .val input x) h.direct.runtime)

theorem writeBase (h : Slot m d c g t .live v) :
    put (base m cls a input x) d c w = base (put m d c w) cls a input x := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  simp [base,frame,scope,Arg.attach,put,Array.setIfInBounds,Array.set_push,
    lt,Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]

theorem dropBase (h : Disposable m false .int 1 q) :
    dropped (base m cls a input x) q = base (dropped m q) cls a input x := by
  cases q with
  | none => rfl
  | some n =>
    obtain ⟨_,ok,_⟩ := h n rfl
    have lt := (Array.getElem?_eq_some_iff.mp ok.present).choose
    simp [base,frame,scope,Arg.attach,dropped,Dynamic.released,Array.setIfInBounds,Array.set_push,
      lt,Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]

end Transfer.Fresh
