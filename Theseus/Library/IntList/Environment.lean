import Theseus.Library.IntList.Physical
import Theseus.Logic.Changes
import Theseus.Library.PointerLocal

/-! Extend the machine stack inside a method while keeping the
caller's blocks and the binding of the implicit receiver accessible. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

structure Environment (m out : Memory) (s : Site) : Prop where
  prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?
  receiver : out.lookup "this" = .ok (.loc (PointerLocal.addr m))
  self : Slot out (PointerLocal.addr m) (Method.self cls s.loc) 0 (.ptr ty) .live (.ptr s.loc)

variable {m out : Memory} {s : Site} {arg : Method.Arg} {d : Addr} {id : String}
  {n : Node} {xs : List Node} {phase : Phase} {j g : Nat} {b : Block} {t : Ty} {v : Value}

namespace Environment

theorem frame (h : Ready m s xs phase) (ok : arg.distinct) :
    Environment m (Method.frame cls s.loc arg m) s := by
  refine ⟨fun _ lt => Method.prior (cls := cls) (a := s.loc) (arg := arg) lt,?_,?_,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,
    Method.runtime (cls := cls) (a := s.loc) (arg := arg) h.runtime⟩
  · cases arg <;> simp only [Method.Arg.distinct] at ok
    · rfl
    all_goals
      simp [Method.frame,Method.scope,Method.Arg.names,Memory.lookup,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm ok)]
      rfl
  · change m.blocks.size ≠ 0
    have := h.layout.bound
    omega
  · cases arg <;> simp [Method.frame,PointerLocal.addr,Method.Arg.attach,Array.getElem?_push]

theorem enter (h : Environment m out s) : Environment m out.enter s := by
  refine ⟨h.prior,?_,h.self.transport rfl ?_⟩
  · simpa [Memory.enter,Memory.lookup,List.findSome?,List.lookup] using h.receiver
  · simpa [Memory.enter,Memory.constantFloor,List.findSome?] using h.self.runtime

theorem place (h : Environment m out s) (ne : id ≠ "this") (block : Block) :
    Environment m (PointerLocal.place out id block) s := by
  have lt : m.blocks.size < out.blocks.size := (Array.getElem?_eq_some_iff.mp h.self.present).choose
  refine ⟨fun j hj => (PointerLocal.prior _ _ (Nat.lt_trans hj lt)).trans (h.prior j hj),?_,
    PointerLocal.slot _ _ h.self⟩
  simpa [PointerLocal.place,Memory.lookup,List.findSome?,List.lookup,beq_eq_false_iff_ne.mpr ne.symm]
    using h.receiver

theorem pad (h : Environment m out s) (holes : Nat) :
    Environment m (Method.padded out holes) s := by
  have lt : m.blocks.size < out.blocks.size := (Array.getElem?_eq_some_iff.mp h.self.present).choose
  exact ⟨fun j hj => (Object.holes_at (Nat.lt_trans hj lt) holes).trans (h.prior j hj),
    h.receiver,h.self.transport (Object.holes_at lt holes) h.self.runtime⟩

theorem slot (h : Environment m out s) (cell : Slot m d b g t .live v) :
    Slot out d b g t .live v :=
  cell.transport (h.prior _ (Array.getElem?_eq_some_iff.mp cell.present).choose) h.self.runtime

theorem ready (h : Environment m out s) (r : Ready m s xs phase) : Ready out s xs phase :=
  r.transport (fun j mem => h.prior j (r.layout.owned mem)) h.self.runtime

theorem inside (h : Environment m out s) (r : Ready m s xs phase)
    (ok : phase = .live ∨ phase = .destroying) : Inside out s (top xs) phase :=
  ⟨(h.ready r).layout.active ok,h.slot r.field,_,h.receiver,h.self.load (by intro eq; cases eq)⟩

theorem guard (h : Environment m out s) (g : Guarded m) : Guarded out :=
  (h.prior 0 (Nat.pos_of_ne_zero g.nz)).trans g

end Environment

end Theseus.Library.IntList
