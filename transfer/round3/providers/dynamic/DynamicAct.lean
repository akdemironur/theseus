import DynamicBranch

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method

variable {p : Program} {m : Memory} {a : Item} {x : Int} {id : String}
  {i : Info} {e : Expr}

theorem Live.staleUpper (h : Live m a) :
    Right (dropped m (ref a.model.2)) a .live := by
  apply MemberSlot.transport h.last _ (dropped_runtime h.rt _)
  intro j _ eq
  exact h.retain (b := .hi) (by simp [loc] at eq; omega)

theorem Live.staleLower (h : Live m a) :
    Left (dropped m (ref a.model.1)) a .live := by
  apply MemberSlot.transport h.first _ (dropped_runtime h.rt _)
  intro j _ eq
  exact h.retain (b := .lo) (by simp [loc] at eq; omega)

theorem outerField (h : Right m a .live) (x : Int) : Right (localBody m a x) a .live :=
  h.transport (fun _ lt _ => Library.Method.prior lt) (Library.Method.runtime h.direct.runtime)

theorem innerField (h : Left m a .live) (x : Int) : Left (localBody m a x).enter a .live := by
  have base : Left (localBody m a x) a .live :=
    h.transport (fun _ lt _ => Library.Method.prior lt) (Library.Method.runtime h.direct.runtime)
  exact base.transport (fun _ _ _ => rfl) base.cell.runtime

theorem receiverHere (h : Direct m (loc a.root) (header a .live) shape.name) (x : Int) :
    Fresh.Receiver (localBody m a x) shape.name (loc a.root) := by
  have nz := (Array.getElem?_eq_some_iff.mp h.present).choose
  exact (Fresh.Receiver.base (m := m) (input := argName) (x := x)
    (by omega) h.runtime (of_decide_eq_true rfl)).enter

theorem renewUpper (h : Live m a)
    (read : Eval p e (Fresh.memory (localBody m a x) id x)
      (.ptr (baseAddress (ref a.model.2))) (Fresh.memory (localBody m a x) id x)) :
    Exec p (.eval (.deleteObj i false e)) (Fresh.memory (localBody m a x) id x)
      (Fresh.memory (localBody (dropped m (ref a.model.2)) a x) id x) := by
  unfold localBody
  rw [← h.upper.ok.commute]
  exact Fresh.drop (h.upper.ok.transport (fun _ _ lt => Library.Method.prior lt)) read

theorem renewLower (h : Live m a)
    (read : Eval p e (Fresh.memory (localBody m a x).enter id x)
      (.ptr (baseAddress (ref a.model.1))) (Fresh.memory (localBody m a x).enter id x)) :
    Exec p (.eval (.deleteObj i false e)) (Fresh.memory (localBody m a x).enter id x)
      (Fresh.memory (localBody (dropped m (ref a.model.1)) a x).enter id x) := by
  have dis : Disposable (localBody m a x).enter false .int 1 (ref a.model.1) :=
    h.lower.ok.transport (fun _ _ lt => Library.Method.prior lt)
  have same : dropped (localBody m a x).enter (ref a.model.1) =
      (dropped (localBody m a x) (ref a.model.1)).enter := by cases ref a.model.1 <;> rfl
  unfold localBody
  rw [← h.lower.ok.commute,← same]
  exact Fresh.drop dis read

theorem freshAt (q : Option Nat) (m : Memory) (a : Item) (x : Int) :
    Value.ptr (loc (m.blocks.size+3)) =
      .ptr (Fresh.fresh (localBody (dropped m q) a x)) := by
  simp [Fresh.fresh,loc,localSize,dropped_size]

theorem storeFresh {q : Option Nat} {d : Addr} {c : Block} {g : Nat} {t : Ty} {v : Value}
    (cell : Slot (dropped m q) d c g t .live v) (a : Item) (x : Int) :
    localBody (put (dropped m q) d c (.ptr (loc (m.blocks.size+3)))) a x =
    put (localBody (dropped m q) a x) d c (.ptr (Fresh.fresh (localBody (dropped m q) a x))) :=
  (put_body (cls := shape.name) (a := loc a.root) (arg := .val argName x)
    (z := .ptr (loc (m.blocks.size+3))) cell).symm.trans
      (congrArg (put (localBody (dropped m q) a x) d c) (freshAt q m a x))

theorem receiveUpper (h : Live m a) (x : Int) :
    localBody (writeNew m a .hi) a x =
    put (localBody (dropped m (ref a.model.2)) a x) (loc (a.root+2)) (member a.root 8 a.model.2)
      (.ptr (Fresh.fresh (localBody (dropped m (ref a.model.2)) a x))) :=
  storeFresh h.staleUpper.cell a x

theorem receiveLower (h : Live m a) (x : Int) :
    (localBody (writeNew m a .lo) a x).enter =
    put (localBody (dropped m (ref a.model.1)) a x).enter (loc (a.root+1)) (member a.root 0 a.model.1)
      (.ptr (Fresh.fresh (localBody (dropped m (ref a.model.1)) a x).enter)) :=
  congrArg Memory.enter (storeFresh h.staleLower.cell a x)

end Transfer.Dynamic
