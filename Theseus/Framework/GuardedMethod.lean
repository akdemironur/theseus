import Theseus.Framework.Method
import Theseus.Logic.Subscript
import Theseus.Logic.PreInc

/-! Direct methods with fall-through guards or returns that discard the
    unexecuted tail of the current block. Return types, operands, the
    declaration IDs and statement locations are checked at invocation. -/

namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

def Definition.argument (d : Definition p) := ((d.fn.params[1]?).map Param.id).getD ""

def Guarded (p : Program) (m : Memory) (ss : List Stmt) (out : Memory) (v : Value) :=
  ∀ k vs, To p (.live (ss.map Instr.exec ++ .leave :: k) vs m)
    (.live (.jump .ret :: k) (v :: vs) out)

variable {p : Program} {m mid out : Memory} {cls id key : String} {a addr : Addr}
  {b c : Block} {arg : Arg} {ty : Ty} {v z : Value} {g : Nat}
  {e l r : Expr} {s reject : Stmt} {ss : List Stmt} {x y t : Int} {op : String}
  {i h u j w : Info}

theorem Guarded.step (exec : Exec p s m mid) (rest : Guarded p mid ss out v) :
    Guarded p m (s::ss) out v := fun _ _ => (exec _ _).trans (rest _ _)

theorem Guarded.returnValue (read : Eval p e m v mid) (idle : mid.actions = []) :
    Guarded p m [.ret (some e)] mid.leave v :=
  fun _ _ => (Arguments.ret read).trans (Arguments.jumpScope idle)

theorem Guarded.allow (zero : Eval p e m (.num 0) m) (rest : Guarded p m ss out v) :
    Guarded p m (.branch e reject .skip :: ss) out v := by
  apply Guarded.step _ rest
  intro k vs
  refine To.step (u := .live (.eval e :: .choose e.info [.exec reject] [.exec .skip] :: k) vs m)
    rfl rfl ?_
  exact (zero _ _).trans ((To.choose (b := false) rfl).trans (Exec.skip k vs))

theorem Guarded.early {other : Stmt} (one : Eval p e m (.num 1) m)
    (read : Eval p l m.enter v m.enter) (idle : m.actions = []) :
    Guarded p m (.branch e (.block [.ret (some l)]) other :: ss) m.leave v := by
  intro k vs
  let K := ss.map Instr.exec ++ .leave :: k
  refine To.step (u := .live (.eval e :: .choose e.info
    [.exec (.block [.ret (some l)])] [.exec other] :: K) vs m) rfl rfl ?_
  refine (one _ _).trans ((To.choose (b := true) rfl).trans ?_)
  refine Arguments.block.trans ((Arguments.ret read).trans ((Arguments.jumpScope rfl).trans ?_))
  have unwind_tail : unwind .ret K = .leave :: .jump .ret :: k := by
    unfold K
    induction ss with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine To.step (u := .live (.leave :: .jump .ret :: k) (v::vs) m) ?_ rfl (To.leave idle)
  change [State.live (unwind .ret K) (v::vs) m] = _
  rw [unwind_tail]

theorem Guarded.invoke (d : Definition p) {barrier : Bool} {result : Ty}
    {order : List Nat} {stack vs : Stack} {k : Code}
    (shape : d.fn = ⟨d.key, ⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      result,.seq [.block ss],barrier⟩)
    (plain : isVirtual d.key = false) (object : Direct m a b cls) (live : b.phase = .live)
    (valid : arg.valid m) (phase : Object.Ordinary k) (space : m.blocks.size + arg.cost ≤ 2^31)
    (hd : gather order stack = (.ptr a :: arg.values,vs))
    (exec : Guarded p (body cls a arg m) ss (frame cls a arg out) v) :
    To p (.live (.invoke i d.key order :: k) stack m)
      (.live k (v :: vs) (padded out arg.cost)) := by
  have found := d.found
  rw [shape] at found
  refine (enter_checked (arg := arg) plain found (phase _ _) object.runtime space valid
    object.mostDerived (object.checkCall (.inl live)) object.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((exec _ _).trans ?_))
  refine To.step (u := .live (.leave :: (if barrier then .barrier :: k else k))
    (v :: vs) (frame cls a arg out)) rfl rfl ?_
  cases barrier
  · exact Library.Method.leave
  · exact Library.Method.leave.trans (Segment.one rfl rfl)

structure Located (m : Memory) (cls : String) (a : Addr) (arg : Arg)
    (key : String) (addr : Addr) (b : Block) (g : Nat) (ty : Ty) (v : Value) : Prop where
  project : ReceiverField (body cls a arg m) a addr key
  slot : Slot m addr b g ty .live v
  readable : v ≠ .uninit

theorem Located.read (field : Located m cls a arg key addr b g ty v) :
    Eval p (.cast i "LValueToRValue" (.member h (.unary j "*" false
      (.cast u "LValueToRValue" (.var w "this"))) key)) (body cls a arg m) v (body cls a arg m) :=
  field.project.read (Library.Method.slot field.slot) field.readable

theorem Located.assign {src : Info} (field : Located m cls a arg key addr b g ty v)
    (rhs : Eval p e (body cls a arg m) z (body cls a arg m)) :
    Exec p (.eval (.binary i "=" (.member h (.unary j "*" false
      (.cast u "LValueToRValue" (.var src "this"))) key) e)) (body cls a arg m)
      (body cls a arg (put m addr b z)) := by
  rw [← put_body field.slot]
  exact field.project.write (Library.Method.slot field.slot) rhs

theorem Located.increase (field : Located m cls a arg key addr b g .int (.num x))
    (typed : i.ty = .int) (safe : Fits (x+1)) (eq : x+1 = y) :
    Exec p (.eval (.unary i "++" false (.member h (.unary j "*" false
      (.cast u "LValueToRValue" (.var w "this"))) key))) (body cls a arg m)
      (body cls a arg (put m addr b (.num y))) := by
  subst y
  rw [← put_body field.slot]
  have cell := Library.Method.slot (cls := cls) (a := a) (arg := arg) field.slot
  exact Exec.discard (Eval.preinc field.project.project typed cell.modifiable
    (cell.load field.readable) safe (cell.write _))

theorem Located.decrease (field : Located m cls a arg key addr b g .int (.num x))
    (typed : i.ty = .int) (safe : Fits (x-1)) (eq : x-1 = y) :
    Exec p (.eval (.unary i "--" false (.member h (.unary j "*" false
      (.cast u "LValueToRValue" (.var w "this"))) key))) (body cls a arg m)
      (body cls a arg (put m addr b (.num y))) := by
  subst y
  rw [← put_body field.slot]
  have cell := Library.Method.slot (cls := cls) (a := a) (arg := arg) field.slot
  exact Exec.discard (Eval.dec (post := false) field.project.project typed cell.modifiable
    (cell.load field.readable) safe (cell.write _))

theorem methodBinary (left : Eval p l m (.num x) m) (right : Eval p r m (.num y) m)
    (order : binaryCode i op l r = [.eval l,.eval r,.binary i op false])
    (flat : callTree? (.binary i op l r) = none)
    (ordinary : Scalar.region? p i op l r = none)
    (plain : isAssign op = false) (comma : (op == ",") = false)
    (safe : integerOp i.ty op x y = .ok (.num t)) :
    Eval p (.binary i op l r) m (.num t) m := by
  apply Eval.binary left right order flat ordinary
  simp [binaryOp,plain,binaryValue,comma,safe,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem methodStore (cell : Slot m addr b g ty .live v)
    (value : Eval p r (body cls a arg m) z (body cls a arg m))
    (place : Eval p l (body cls a arg m) (.loc addr) (body cls a arg m)) :
    Exec p (.eval (.binary i "=" l r)) (body cls a arg m)
      (body cls a arg (put m addr b z)) := by
  rw [← put_body cell]
  exact Exec.discard (eval_assign value place (Library.Method.slot cell))

end Theseus.Framework
