import DynamicBranch

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

variable {p : Program} {m : Memory} {a : Item} {x : Int}
  {i j : Info} {e : Expr}

abbrev AtField (m : Memory) (a : Item) :=
  MemberSlot m (site a).loc (site a).field shape.name pendingField.id
    ((site a).header .live) (elem a) 0 (.ptr .int) (ptr a)

theorem liftField (h : AtField m a) (x : Int) :
    AtField (localBody m a x) a :=
  h.transport (fun _ lt _ => Library.Method.prior lt) (Library.Method.runtime h.direct.runtime)

theorem self (h : AtField m a) (x : Int) :
    Fresh.Receiver (localBody m a x) shape.name (site a).loc := by
  have nz := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  exact (Fresh.Receiver.base (m := m) (input := input) (x := x)
    (by omega) h.direct.runtime (of_decide_eq_true rfl)).enter

theorem localSize (m : Memory) (a : Item) (x : Int) :
    (localBody m a x).blocks.size = m.blocks.size + 2 := by
  simp [Memory.enter,MemberSlot.frameSize,Arg.cost]

theorem receive (h : Ready m a) (x : Int) :
    localBody (putPtr m a (some x)) a x =
    put (localBody (dropped m (point a)) a x) (site a).field (elem a)
      (.ptr (Fresh.fresh (localBody (dropped m (point a)) a x))) := by
  have val : ptr (changeTo m a (some x)) =
      .ptr (Fresh.fresh (localBody (dropped m (point a)) a x)) := by
    simp [ptr,changeTo,point,baseAddress,Fresh.fresh,localSize,dropped_size]
  unfold putPtr localBody
  rw [← put_body h.stale.cell,val]

theorem nestedField (h : AtField m a) (x : Int) :
    AtField (localBody m a x).enter.enter a :=
  (liftField h x).transport (fun _ _ _ => rfl) (liftField h x).cell.runtime

theorem nestedView (h : AtField m a) (x : Int) :
    ReceiverField (localBody m a x).enter.enter (site a).loc (site a).field pendingField.id := by
  obtain ⟨f,found,bind⟩ := h.binding
  obtain ⟨_,name,here⟩ := (self h x).enter.enter
  exact ReceiverField.ofDirect (nestedField h x).direct found bind
    ⟨_,name,here.load (by intro eq; cases eq)⟩

theorem remove (h : Ready m a)
    (read : Eval p e (localBody m a x).enter.enter (.ptr (baseAddress (point a)))
      (localBody m a x).enter.enter) :
    Exec p (.eval (.deleteObj i false e)) (localBody m a x).enter.enter
      (localBody (dropped m (point a)) a x).enter.enter := by
  have dis : Disposable (localBody m a x).enter.enter false .int 1 (point a) :=
    h.lease.transport (fun _ _ lt => Library.Method.prior lt)
  have same : dropped (localBody m a x).enter.enter (point a) =
      (dropped (localBody m a x) (point a)).enter.enter := by cases point a <;> rfl
  unfold localBody
  rw [← h.lease.commute,← same]
  exact Exec.discard (dis.eval (fun _ => rfl) read)

theorem clear (h : Ready m a) (x : Int) :
    (localBody (putPtr m a none) a x).enter.enter =
    put (localBody (dropped m (point a)) a x).enter.enter (site a).field (elem a) (.ptr .null) := by
  unfold putPtr localBody
  rw [← put_body h.stale.cell]
  rfl

theorem innerField (h : AtField m a) (x : Int) :
    AtField (localBody m a x).enter a :=
  (liftField h x).transport (fun _ _ _ => rfl) (liftField h x).cell.runtime

theorem innerView (h : AtField m a) (x : Int) :
    ReceiverField (localBody m a x).enter (site a).loc (site a).field pendingField.id := by
  obtain ⟨f,found,bind⟩ := h.binding
  obtain ⟨_,name,here⟩ := (self h x).enter
  exact ReceiverField.ofDirect (innerField h x).direct found bind
    ⟨_,name,here.load (by intro eq; cases eq)⟩

theorem nestedInput (rt : m.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j input)) (localBody m a x).enter.enter (.num x)
      (localBody m a x).enter.enter := by
  have name : (localBody m a x).enter.enter.lookup input = .ok (.loc ⟨m.blocks.size+1,0⟩) :=
    arguments m a x
  have slot := inputSlot (a := a) (x := x) rt
  exact eval_read (Eval.var name) (slot.transport rfl slot.runtime) (by intro eq; cases eq)

end Transfer.Dynamic
