import ArrayState
import Theseus.Framework.Branches

namespace Transfer.Array
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {a : Item} {xs : Raw} {arg : Method.Arg}
  {r d : Addr} {e l : Expr} {i : Info} {x : Int}

theorem Image.receiver (h : Image m a xs) (ok : arg.distinct) :
    ReceiverField (Method.body shape.name (site a).loc arg m) (site a).loc (site a).field key :=
  ReceiverField.inside h.direct (member := ⟨key,false,(site a).field,0⟩) rfl rfl ok

theorem inner (h : ReceiverField m r d key) : ReceiverField m.enter r d key :=
  ⟨by obtain ⟨t,loc,read⟩ := h.receiver; exact ⟨t,loc,read⟩,h.object,h.field⟩

theorem projected {b : Block} {v : Value}
    (cell : Slot m d b 0 .int .live v) (direct : b.arraySite = none)
    (base : Eval p e m (.loc d) m) :
    Eval p (.cast i "ArrayToPointerDecay" e) m (.ptr d) m := by
  apply Eval.cast base (by decide)
  change m.address (.loc d) = _
  simp [Memory.address,cell.element,direct,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Image.argument {j : Info} (h : Image m a xs) :
    let mem := (Method.body shape.name (site a).loc (.val input x) m).enter
    Eval p (.cast i "LValueToRValue" (.var j input)) mem (.num x) mem := by
  intro mem
  let loc : Addr := ⟨m.blocks.size+1,0⟩
  have ref : mem.lookup input = .ok (.loc loc) := by
    simp [mem,Method.body,Method.frame,Method.scope,Method.Arg.names,Memory.enter,
      Memory.lookup,List.findSome?,List.lookup,loc]
    rfl
  have live : Slot mem loc (Method.param .int (.num x)) 0 .int .live (.num x) :=
    ⟨Nat.succ_ne_zero _,by simp only [loc,mem,Method.body,Method.frame,Method.Arg.attach,
      Memory.enter,_root_.Array.getElem?_push,_root_.Array.size_push,↓reduceIte],Nat.zero_lt_one,
     rfl,rfl,rfl,rfl,trivial,h.runtime⟩
  exact eval_read (Eval.var ref) live (by intro eq; cases eq)

theorem bracedSlot {b : Block} {v : Value} (h : Slot m d b 0 .int .live v) :
    Slot (Method.body shape.name r arg m).enter d b 0 .int .live v :=
  (Method.slot (cls := shape.name) (a := r) (arg := arg) h).transport rfl
    (h.runtime)

theorem bracedWrite {b : Block} {v w : Value} (slot : Slot m d b 0 .int .live v)
    (rhs : Eval p e (Method.body shape.name r arg m).enter w (Method.body shape.name r arg m).enter)
    (lhs : Eval p l (Method.body shape.name r arg m).enter (.loc d) (Method.body shape.name r arg m).enter) :
    Exec p (.eval (.binary i "=" l e)) (Method.body shape.name r arg m).enter
      (Method.body shape.name r arg (put m d b w)).enter := by
  rw [← Method.put_body slot]
  exact Exec.discard (eval_assign rhs lhs (bracedSlot slot))

def storeBase (m : Memory) (a : Item) (xs : Raw) (x : Int) :=
  put m ⟨a.root+1,1⟩ (member a.root xs) (.num x)

def storeLow (m : Memory) (a : Item) (xs : Raw) (x : Int) :=
  put m (site a).field (member a.root xs) (.num x)

theorem Image.baseWritten (h : Image m a xs) (x : Int) :
    Image (storeBase m a xs x) {a with model := (a.model.1,x)} (xs.insert 1 (.num x)) := by
  have after := h.tail.after (w := .num x) trivial
  refine ⟨h.nz,?_,after.present,?_,after.stored,h.runtime⟩
  · simp [storeBase,put,h.root,site]
  · simpa [Std.TreeMap.getD_insert] using h.first

theorem Image.lowWritten (h : Image m a xs) (x : Int) :
    Image (storeLow m a xs x) {a with model := (x,a.model.2)} (xs.insert 0 (.num x)) := by
  have after := h.head.after (w := .num x) trivial
  refine ⟨h.nz,?_,after.present,after.stored,?_,h.runtime⟩
  · simp [storeLow,site,OneField.Site.field,put,h.root]
  · simpa [Std.TreeMap.getD_insert] using h.second

theorem branch {hit : Bool} {yes no : Stmt}
    (test : Eval p e m (boolean hit) m)
    (chosen : Exec p (if hit then yes else no) m out) : Exec p (.branch e yes no) m out :=
  fun _ _ => (Branch.select test).trans (chosen _ _)

def changed (m : Memory) (a : Item) (xs : Raw) (x : Int) :=
  if 9 < x then storeBase m a xs x else storeLow m a xs x

theorem mutation (link : Header.Linked library p) (h : Image m a xs) (x : Int) :
    FieldEffect p submit.name (site a).loc [.num x] m (changed m a xs x) .unit 2 := by
  intro i order stack k vs gathered phase room
  let arg := Method.Arg.val input x
  have distinct : arg.distinct := of_decide_eq_true (p := input ≠ "this") rfl
  have receiver := h.receiver distinct
  apply MethodBody.enter (update.link link) arg h.direct rfl rfl (.inl rfl) trivial gathered phase room
  refine MethodBody.step (next := .none) (mid := changed m a xs x) ?_
    (MethodBody.fall rfl (of_decide_eq_true rfl))
  refine branch (hit := decide (9 < x)) ?_ ?_
  · exact Eval.binary (x := x) (y := 9) (Method.val h.runtime) Eval.lit rfl rfl rfl rfl
  by_cases high : 9 < x
  · simp only [changed,high,decide_true,↓reduceIte]
    apply Flow.block (mid := (Method.body shape.name (site a).loc arg (storeBase m a xs x)).enter)
    · apply Flow.one
      refine bracedWrite h.tail (h.argument (x := x)) ?_
      exact eval_subscript (projected (bracedSlot h.head) rfl (inner receiver).project)
        (j := 1) Eval.lit (bracedSlot h.tail) rfl
    · exact fun _ _ => To.leave rfl
  · simp only [changed,high,decide_false,Bool.false_eq_true,↓reduceIte]
    apply Flow.block (mid := (Method.body shape.name (site a).loc arg (storeLow m a xs x)).enter)
    · apply Flow.one
      refine bracedWrite h.head (h.argument (x := x)) ?_
      exact eval_subscript (projected (bracedSlot h.head) rfl (inner receiver).project)
        (j := 0) Eval.lit (bracedSlot h.head) rfl
    · exact fun _ _ => To.leave rfl

end Transfer.Array
