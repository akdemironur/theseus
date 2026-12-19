import Theseus.Logic.GuardLocal
import Theseus.Framework.Progress
import Theseus.Framework.Select
import Theseus.Library.Method
import Theseus.Library.PointerLocal

/-! Direct nonthrowing methods with an implicit receiver. A falling
    block accounts for all iteration locals in the final slot count.
    The continuation may belong to an enclosing destructor. -/
namespace Theseus.Framework
open Logic Library Library.Method

def Flow (p : Program) (ss : List Stmt) (m out : Memory) : Prop :=
  ∀ k vs, To p (.live (ss.map Instr.exec ++ k) vs m) (.live k vs out)

variable {p : Program} {ss : List Stmt} {m mid out : Memory} {s : Stmt}
  {id cls : String} {k : Code} {vs args : Stack} {t : Ty} {a b : Addr}
  {i : Info} {order : List Nat} {cost : Nat} {d : Definition p}

theorem Flow.next (first : Exec p s m mid) (rest : Flow p ss mid out) :
    Flow p (s::ss) m out := fun _ _ => (first _ _).trans (rest _ _)

theorem Flow.endAt (h : m = out) : Flow p [] m out := by
  subst out
  exact fun _ _ => .refl

theorem Flow.one (first : Exec p s m out) : Flow p [s] m out :=
  .next first (.endAt rfl)

theorem Flow.block (run : Flow p ss m.enter mid)
    (leave : ∀ k vs, To p (.live (.leave :: k) vs mid) (.live k vs out)) :
    Exec p (.block ss) m out := by
  intro k vs
  exact Arguments.block.trans ((run _ _).trans (leave k vs))

theorem Flow.pointer (run : Flow p ss m.enter
    (PointerLocal.place mid id (PointerLocal.filled id t a))) :
    Exec p (.block ss) m (padded mid 1) :=
  block run (fun _ _ => PointerLocal.stable_leave.to)

/-- A dispatchable receiver. A checked view may supply these facts both
    in the live phase and while running a destructor. -/
structure Callable (m : Memory) (cls : String) (a : Addr) : Prop where
  runtime : m.constantFloor = none
  derived : m.mostDerived (.ptr a) = .ok (.loc a)
  valid : m.checkCall (.loc a) = .ok ()
  name : m.recordName (.ptr a) = .ok cls

theorem Definition.voidMethod
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record cls),false⟩],.void,.seq [.block ss],true⟩)
    (direct : isVirtual d.key = false) (notMain : d.key ≠ "main")
    (self : Callable m cls a)
    (phase : dispatchPhase m (.loc a) k = .loc a)
    (room : m.blocks.size + 1 ≤ 2^31)
    (gathered : gather order args = ([.ptr a],vs))
    (run : Flow p ss (body cls a .none m) (padded (frame cls a .none out) cost).enter) :
    To p (.live (.invoke i d.key order :: k) args m)
      (.live k (.unit :: vs) (padded out (cost+1))) := by
  have found := d.found
  rw [shape] at found
  refine (enter_checked (arg := .none) direct found phase self.runtime room trivial
    self.derived self.valid self.name gathered).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((run _ _).trans ?_))
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (padded (frame cls a .none out) cost)) ?_ rfl ?_
  · change [fallthrough d.key .void _ _ _] = _
    simp [fallthrough,notMain]
    rfl
  exact (leave_padded rfl cost).trans (Segment.one rfl rfl)

end Theseus.Framework

namespace Theseus.Framework
open Logic Library Library.Method
variable {p : Program} {m out : Memory} {id : String} {t : Ty} {a : Addr}
  {i j : Info} {e : Expr}

/-- The old local initializer sees reserved storage, not an initialized
    pointer. The caller supplies the slot bound and a non-null binding. -/
abbrev savedPtr (m : Memory) (id : String) (t : Ty) (a : Addr) :=
  PointerLocal.place m id (PointerLocal.filled id t a)

theorem savePointer {ss : List Stmt} {cast : String}
    (room : m.blocks.size < 2^31) (nz : m.blocks.size ≠ 0)
    (read : Eval p (.cast i cast e) (PointerLocal.place m id (PointerLocal.reserved id t))
      (.ptr a) (PointerLocal.place m id (PointerLocal.reserved id t)))
    (rest : Flow p ss (savedPtr m id t a) out) :
    Flow p (.seq [.decl ⟨id,.ptr t,false⟩ (.cast i cast e)] :: ss) m.enter out :=
  Flow.next (PointerLocal.declare room nz read) rest

theorem readMember {d b : Addr} {field : String} {g : Nat} {x : Value}
    {c : Block} {ty : Ty} {k : Info}
    (ptr : Eval p e m (.ptr b) m) (valid : m.designate (.ptr b) = .ok (.loc b))
    (member : m.member (.loc b) field = .ok (.loc d))
    (value : Indexed.Slot m d c g ty .live x) (live : x ≠ .uninit) :
    Eval p (.cast i "LValueToRValue" (.member j (.unary k "*" false e) field)) m x m :=
  Indexed.eval_read (Eval.member (Eval.dereference ptr valid) member) value live

end Theseus.Framework

namespace Theseus.Framework
open Logic

/-- The model supplies a zero-offset pointer and its empty predicate.
    Both operand orders and the reserved null block are checked. -/
def NullTest (a : Addr) (empty : Bool) : Prop :=
  a = ⟨a.block,0⟩ ∧ (a.block == 0) = empty ∧ (a.block != 0) = !empty

namespace NullTest
variable {p : Program} {m : Memory} {l r : Expr} {i : Info} {a : Addr} {empty : Bool}

theorem nonempty (h : NullTest a empty) (g : m.blocks[0]? = some none) (ty : i.ty = .bool)
    (plan : ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m])
    (left : Eval p l m (.ptr a) m) (right : Eval p r m (.ptr .null) m) :
    Eval p (.binary i "!=" l r) m (boolean (!empty)) m := by
  obtain ⟨shape,_,valid⟩ := h
  rw [shape] at left
  rw [← valid]
  exact Eval.null_ne g ty plan left right

theorem vacant (h : NullTest a empty) (g : m.blocks[0]? = some none) (ty : i.ty = .bool)
    (plan : ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary i "==" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "==" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "==" true :: k) vs m])
    (left : Eval p l m (.ptr a) m) (right : Eval p r m (.ptr .null) m) :
    Eval p (.binary i "==" l r) m (boolean empty) m := by
  obtain ⟨shape,valid,_⟩ := h
  rw [shape] at left
  rw [← valid]
  exact Eval.null_eq g ty plan left right

end NullTest
end Theseus.Framework

namespace Theseus.Framework.Flow
open Logic Library Library.Method
theorem withPointer {ss : List Stmt} {p : Program} {m mid : Memory} {id cast : String}
    {t : Ty} {a : Addr} {i : Info} {e : Expr}
    (room : m.blocks.size < 2^31) (nz : m.blocks.size ≠ 0)
    (read : Eval p (.cast i cast e) (PointerLocal.place m id (PointerLocal.reserved id t))
      (.ptr a) (PointerLocal.place m id (PointerLocal.reserved id t)))
    (run : Flow p ss (savedPtr m id t a) (savedPtr mid id t a)) :
    Exec p (.block (.seq [.decl ⟨id,.ptr t,false⟩ (.cast i cast e)] :: ss)) m (padded mid 1) :=
  pointer (savePointer room nz read run)
end Theseus.Framework.Flow

namespace Theseus.Framework
open Logic Library Library.Method

/-- A nonthrowing observer with a local return. The selected body fixes
    the expression and the declared result type. -/
theorem Definition.observe {p : Program} {d : Definition p} {cls : String}
    {a : Addr} {m : Memory} {e : Expr} {v : Value} {t : Ty} {k : Code}
    {i : Info} {order : List Nat} {args vs : Stack}
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record cls),false⟩],t,
      .seq [.block [.ret (some e)]],true⟩)
    (direct : isVirtual d.key = false) (self : Callable m cls a)
    (phase : dispatchPhase m (.loc a) k = .loc a)
    (room : m.blocks.size + 1 ≤ 2^31)
    (gathered : gather order args = ([.ptr a],vs))
    (read : Eval p e (body cls a .none m) v (body cls a .none m)) :
    To p (.live (.invoke i d.key order :: k) args m)
      (.live k (v :: vs) (padded m 1)) := by
  have found := d.found
  rw [shape] at found
  refine (enter_checked (arg := .none) direct found phase self.runtime room trivial
    self.derived self.valid self.name gathered).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((Arguments.ret read).trans ?_))
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (frame cls a .none m)) rfl rfl ?_
  exact Library.Method.leave.trans (Segment.one rfl rfl)
end Theseus.Framework
