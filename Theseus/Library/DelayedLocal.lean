import Theseus.Library.PointerLocal
import Theseus.Library.LocalDestroy
import Theseus.Library.Padding
import Theseus.Logic.OrdinaryEval

/-! A pointer initializer may itself call a method. The reserved
slot precedes the holes left by the call and must be initialized and
read at its original address, even after subsequent calls. -/
namespace Theseus.Library.PointerLocal
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr}
  {i j : Info} {e : Expr} {n : Nat} {k : Code} {vs : Stack}

theorem delayed_init (nz : m.blocks.size ≠ 0) :
    (Method.padded (place m id (reserved id t)) n).initScalar (addr m) (.ptr a) =
      .ok (Method.padded (place m id (filled id t a)) n) := by
  simp only [Memory.initScalar,Memory.element,Memory.storageAt,place,addr,Method.padded,
    LocalRetire.current,nz,↓reduceIte]
  simp (disch := simp) [Bind.bind,Except.bind,Pure.pure,Except.pure,filled,reserved,
    LocalRetire.set_holes]
  simp [Array.setIfInBounds,Array.set_push]

theorem delayed_finish (nz : m.blocks.size ≠ 0) :
    To p (.live (.initLocal i ⟨id,.ptr t,false⟩ (addr m) :: k) (.ptr a :: vs)
      (Method.padded (place m id (reserved id t)) n))
      (.live k vs (Method.padded (place m id (filled id t a)) n)) := by
  refine Segment.one ?_ rfl
  change [finishLocal i ⟨id,.ptr t,false⟩ (addr m) k (.ptr a :: vs)
    (Method.padded (place m id (reserved id t)) n)] = _
  simp [finishLocal,pop,delayed_init nz,Bind.bind,Except.bind,Pure.pure,Except.pure,checked]

theorem delayed_declare {cast : String} (room : m.blocks.size < 2^31) (nz : m.blocks.size ≠ 0)
    (read : OrdinaryEval p (.cast i cast e) (place m id (reserved id t)) (.ptr a)
      (Method.padded (place m id (reserved id t)) n))
    (phase : Object.Ordinary k) :
    To p (.live (.exec (.seq [.decl ⟨id,.ptr t,false⟩ (.cast i cast e)]) :: k) vs m.enter)
      (.live k vs (Method.padded (place m id (filled id t a)) n)) := by
  refine Arguments.seq.trans ((begin room).to.trans ?_)
  exact (read (.initLocal i ⟨id,.ptr t,false⟩ (addr m) :: k) vs phase).trans (delayed_finish nz)

theorem delayed_read (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    let mem := Method.padded (place m id (filled id t a)) n
    Eval p (.cast i "LValueToRValue" (.var j id)) mem (.ptr a) mem := by
  intro mem
  have name : mem.lookup id = .ok (.loc (addr m)) := by
    simp [mem,Method.padded,place,Memory.lookup,List.lookup]
    rfl
  have h : Slot mem (addr m) (filled id t a) 0 (.ptr t) .live (.ptr a) :=
    ⟨nz,LocalRetire.current,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime id (filled id t a) rt⟩
  exact eval_read (Eval.var name) h (by intro eq; cases eq)

theorem delayed_leave :
    To p (.live (.leave :: k) vs (Method.padded (place m id (filled id t a)) n))
      (.live k vs (Method.padded m (n+1))) := by
  have clear : (Method.padded (place m id (filled id t a)) n).leave =
      Method.padded m (n+1) := by
    exact LocalRetire.release (b := filled id t a) (n := n) (bs := m.blocks) (s := m.scopes)
      (by constructor <;> rfl) rfl
  rw [← clear]
  apply Arguments.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,Method.padded,place,empty]

end Theseus.Library.PointerLocal
