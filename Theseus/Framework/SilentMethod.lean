import Theseus.Framework.MethodBlock
import Theseus.Library.Padding
import Theseus.Logic.StableRules

/-! A pointer declared in a surrounding scope survives an arbitrary number
    of inner scopes. Track the exact previous slot and expired suffix. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library
variable {m : Memory} {a b : Addr} {id : String} {t : Ty} {n : Nat}
  {p : Program} {k : Code} {vs : Stack}

abbrev parked (m : Memory) (id : String) (t : Ty) (a : Addr) (n : Nat) :=
  Method.padded (savedPtr m id t a) n

theorem parked.lookup :
    (parked m id t a n).lookup id = .ok (.loc (PointerLocal.addr m)) := by
  simp [parked,Method.padded,savedPtr,PointerLocal.place,Memory.lookup,List.lookup]
  rfl

theorem parked.slot (nz : m.blocks.size ≠ 0) (runtime : m.constantFloor = none) :
    Slot (parked m id t a n) (PointerLocal.addr m) (PointerLocal.filled id t a)
      0 (.ptr t) .live (.ptr a) := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,PointerLocal.runtime id (PointerLocal.filled id t a) runtime⟩
  have lt : m.blocks.size < (savedPtr m id t a).blocks.size := by
    simp [savedPtr,PointerLocal.place]
  exact (Object.holes_at lt n).trans (by simp [savedPtr,PointerLocal.place])

theorem parked.updated (nz : m.blocks.size ≠ 0) (runtime : m.constantFloor = none) :
    put (parked m id t a n) (PointerLocal.addr m) (PointerLocal.filled id t a) (.ptr b) =
      parked m id t b n := by
  unfold parked
  rw [Method.put_pad (m := savedPtr m id t a)
    (parked.slot (n := 0) (id := id) (t := t) (a := a) nz runtime)]
  simp [put,savedPtr,PointerLocal.place,PointerLocal.addr,Array.setIfInBounds,Array.set_push]
  rfl

private theorem padded_local (n : Nat) :
    (Method.padded (savedPtr m id t a) n).leave = Method.padded m (n+1) := by
  let bs := m.blocks.push (some (PointerLocal.filled id t a))
  have f : (Object.holes bs n)[m.blocks.size]? = some (some (PointerLocal.filled id t a)) :=
    (Object.holes_at (by simp [bs] : m.blocks.size < bs.size) n).trans (by simp [bs])
  have eq : (Object.holes bs n).setIfInBounds m.blocks.size none =
      Object.holes m.blocks (n+1) := by
    clear f
    induction n with
    | zero => simp [Object.holes,bs,Array.setIfInBounds,Array.set_push]
    | succ n ih =>
      have lt : m.blocks.size < (Object.holes bs n).size := by
        simp [Object.holes_size,bs]; omega
      rw [Object.holes,Object.holes]
      simpa [Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt] using
        congrArg (fun arr => arr.push none) ih
  change Method.release ⟨Object.holes bs n,m.scopes⟩ m.blocks.size = _
  have positive : (Object.holes bs n).size ≠ 0 := by simp [Object.holes_size,bs]
  unfold Method.release
  simp only [f,Memory.expire]
  cases size : (Object.holes bs n).size with
  | zero => contradiction
  | succ r =>
    rw [Memory.retire,f]
    exact congrArg (fun blocks => Memory.mk blocks m.scopes) eq

theorem parked.leave :
    Stable p (.live (.leave :: k) vs (parked m id t a n))
      (.live k vs (Method.padded m (n+1))) := by
  have hp : SameInventory m (savedPtr m id t a) := PointerLocal.inventory rfl
  refine Stable.leave ?_ (padded_local n)
    ((hp.trans Method.pad_inventory).symm.trans Method.pad_inventory)
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,parked,Method.padded,savedPtr,PointerLocal.place,empty]

namespace While

/-! Rank and all-path progress for a destructive traversal with a fixed
    dynamic storage inventory. The block can retire automatic locals. -/

open Logic

variable {α : Type} {p : Program} {e : Expr} {body : Stmt} {m out : Memory}

theorem stable {xs : List α} (I : List α → Memory → Prop) (start : I xs m)
    (guard : ∀ ys u, I ys u → Stable.Eval p e u (boolean (!ys.isEmpty)) u)
    (step : ∀ y ys u, I (y::ys) u → ∃ v, I ys v ∧ Stable.Exec p body u v)
    (exit : ∀ u, I [] u → u = out) :
    Stable.Exec p (.loop e body .skip true) m out := by
  intro k vs
  refine Stable.step (rest := loopTest e body .skip ++ k) (ws := vs) rfl rfl ?_
  induction xs generalizing m with
  | nil =>
    refine ((guard _ _ start) _ _).trans ((Stable.choose (b := false) rfl).trans ?_)
    rw [exit _ start]
    exact .refl
  | cons y ys ih =>
    refine ((guard _ _ start) _ _).trans ((Stable.choose (b := true) rfl).trans ?_)
    obtain ⟨v,h,run⟩ := step y ys m start
    refine (run _ _).trans ?_
    refine Stable.step (rest := .exec .skip :: (loopTest e body .skip ++ k)) (ws := vs) rfl rfl ?_
    exact (Stable.Exec.skip _ _).trans (ih h)

end While

/-! Method composition without dynamic allocation events. Each local
    step proves the stronger inventory judgment, including both paths of
    a comparison. -/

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
