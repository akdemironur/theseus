import LagIncoming

/-! Reading the input after allocation and transferring the proposal
inside a nested statement block. Both allocations may be live. -/
namespace Transfer.Lifetime.Trial
open Theseus Logic Logic.Indexed Framework Library Library.Method Library.PointerLocal

variable {m : Memory} {p : Program} {i j l r u : Info} {a d : Addr} {b c : Block}
  {t : Ty} {g : Nat} {v w : Value} {q : Option Nat} {x : Int} {e : Expr}
  {id key cls input : String}

theorem argument (ne : id ≠ input)
    (name : m.lookup input = .ok (.loc a)) (val : Slot m a b g .int .live (.num x)) :
    Eval p (.cast i "LValueToRValue" (.var j input))
      (Fresh.memory m id x) (.num x) (Fresh.memory m id x) := by
  have read : (Fresh.memory m id x).lookup input = .ok (.loc a) := by
    simpa [Fresh.memory,Fresh.pushed,Dynamic.install,place,Memory.lookup,List.lookup,
      List.findSome?,beq_eq_false_iff_ne.mpr (Ne.symm ne)] using name
  exact eval_read (Eval.var read) (Fresh.slot val) (by intro eq; cases eq)

theorem inner (h : ReceiverField m a d key) : ReceiverField m.enter a d key :=
  ⟨by obtain ⟨z,loc,read⟩ := h.receiver; exact ⟨z,loc,read⟩,h.object,h.field⟩

theorem inside (h : Slot m d c g t .live v) : Slot m.enter d c g t .live v :=
  h.transport rfl h.runtime

theorem readLocal (nz : m.blocks.size ≠ 0) (time : m.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j id))
      (Fresh.memory m id x).enter (.ptr (Fresh.fresh m)) (Fresh.memory m id x).enter := by
  have name : (Fresh.memory m id x).lookup id = .ok (.loc (addr m)) := by
    simp [Fresh.memory,Fresh.pushed,Dynamic.install,place,Memory.lookup,List.lookup]
    rfl
  have own : Slot (Fresh.memory m id x) (addr m) (filled id .int (Fresh.fresh m)) 0 (.ptr .int)
      .live (.ptr (Fresh.fresh m)) := by
    refine ⟨nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,Fresh.rt id x time⟩
    simp [Fresh.memory,Fresh.pushed,Dynamic.install,place,addr,Array.getElem?_push]
  have here : (Fresh.memory m id x).enter.lookup id = .ok (.loc (addr m)) := name
  exact eval_read (Eval.var here) (inside own) (by intro eq; cases eq)

theorem dropEntered (m : Memory) (q : Option Nat) :
    dropped m.enter q = (dropped m q).enter := by cases q <;> rfl

theorem releaseOld (h : Disposable m false .int 1 q)
    (read : Eval p e (Fresh.memory m id x).enter (.ptr (baseAddress q)) (Fresh.memory m id x).enter) :
    Exec p (.eval (.deleteObj i false e)) (Fresh.memory m id x).enter
      (Fresh.memory (dropped m q) id x).enter := by
  have own : Disposable (Fresh.memory m id x).enter false .int 1 q :=
    h.transport (fun _ _ lt => Fresh.prior id x lt)
  have eq : dropped (Fresh.memory m id x) q = Fresh.memory (dropped m q) id x := by
    cases q with
    | none => rfl
    | some n =>
      obtain ⟨_,ok,_⟩ := h n rfl
      have lt := (Array.getElem?_eq_some_iff.mp ok.present).choose
      simp [Fresh.memory,Fresh.pushed,Dynamic.install,dropped,Dynamic.released,place,addr,Fresh.fresh,
        Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]
  rw [← eq,← dropEntered]
  exact Exec.discard (own.eval (fun _ => rfl) read)

theorem replace (h : MemberSlot m a d cls key b c g t v)
    (rcv : Fresh.Receiver m cls a) (free : id ≠ "this")
    (rhs : Eval p e (Fresh.memory m id x).enter w (Fresh.memory m id x).enter) :
    Exec p (.eval (.binary r "=" (.member i (.unary j "*" false
      (.cast u "LValueToRValue" (.var l "this"))) key) e))
      (Fresh.memory m id x).enter (Fresh.memory (put m d c w) id x).enter := by
  rw [← Fresh.commute h.cell]
  exact (inner (Fresh.project h rcv free)).write (inside (Fresh.slot h.cell)) rhs

end Transfer.Lifetime.Trial
