import Theseus.Framework.LastPointer
import Theseus.Framework.StableLoop

/-! Method composition without dynamic allocation events. Each local
    step proves the stronger inventory judgment, including both paths of
    a comparison. -/
namespace Theseus.Framework
open Logic Library Library.Method
variable {p : Program} {ss : List Stmt} {m mid out : Memory} {s : Stmt}
  {id cls : String} {k : Code} {vs args : Stack} {t : Ty} {a b : Addr}
  {i : Info} {order : List Nat} {cost : Nat} {d : Definition p}

def Silent (p : Program) (ss : List Stmt) (m out : Memory) : Prop :=
  ∀ k vs, Stable p (.live (ss.map Instr.exec ++ k) vs m) (.live k vs out)

theorem Silent.next (first : Stable.Exec p s m mid) (rest : Silent p ss mid out) :
    Silent p (s::ss) m out := fun _ _ => (first _ _).trans (rest _ _)

theorem Silent.done (h : m = out) : Silent p [] m out := by
  subst out
  exact fun _ _ => .refl

theorem Silent.localPointer {cast : String} {e : Expr}
    (room : m.blocks.size < 2^31) (nz : m.blocks.size ≠ 0)
    (value : Stable.Eval p (.cast i cast e) (PointerLocal.place m id (PointerLocal.reserved id t))
      (.ptr a) (PointerLocal.place m id (PointerLocal.reserved id t)))
    (run : Silent p ss (savedPtr m id t a) (savedPtr mid id t a)) :
    Stable.Exec p (.block (.seq [.decl ⟨id,.ptr t,false⟩ (.cast i cast e)] :: ss)) m
      (padded mid 1) := by
  intro k vs
  exact Stable.block.trans ((PointerLocal.stable_declare room nz value _ _).trans
    ((run _ _).trans PointerLocal.stable_leave))

theorem Definition.stableMethod
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record cls),false⟩],.void,.seq [.block ss],true⟩)
    (direct : isVirtual d.key = false) (notMain : d.key ≠ "main")
    (self : Callable m cls a)
    (phase : dispatchPhase m (.loc a) k = .loc a)
    (room : m.blocks.size + 1 ≤ 2^31)
    (gathered : gather order args = ([.ptr a],vs))
    (run : Silent p ss (body cls a .none m) mid)
    (close : ∀ k vs, Stable p (.live (.leave :: k) vs mid)
      (.live k vs (padded (frame cls a .none out) cost))) :
    Stable p (.live (.invoke i d.key order :: k) args m)
      (.live k (.unit :: vs) (padded out (cost+1))) := by
  have found := d.found
  rw [shape] at found
  refine (stable_enter direct found phase self.runtime room self.derived self.valid self.name gathered).trans ?_
  refine Stable.seq.trans (Stable.block.trans ((run _ _).trans ((close _ _).trans ?_)))
  refine Stable.step (rest := .leave :: .barrier :: k) (ws := .unit :: vs) ?_ rfl ?_
  · change [fallthrough d.key .void _ _ _] = _
    simp [fallthrough,notMain]
    rfl
  exact stable_leave.trans (Stable.one rfl rfl .refl)

theorem NullTest.stable {empty : Bool} {l r : Expr} (h : NullTest a empty)
    (g : m.blocks[0]? = some none) (ty : i.ty = .bool)
    (plan : ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m])
    (left : Stable.Eval p l m (.ptr a) m) (right : Stable.Eval p r m (.ptr .null) m) :
    Stable.Eval p (.binary i "!=" l r) m (boolean (!empty)) m := by
  obtain ⟨shape,_,valid⟩ := h
  rw [shape] at left
  rw [← valid]
  exact Stable.Eval.null_ne g ty plan left right

end Theseus.Framework
