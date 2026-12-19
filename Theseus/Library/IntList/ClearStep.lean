import Theseus.Library.IntList.Detach
import Theseus.Logic.ManyRules

/-! The lexical block of one clear iteration reserves a pointer,
advances the head, deletes through that pointer and retires it. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

abbrev localPtr (m : Memory) (id : String) (a : Addr) :=
  PointerLocal.place m id (PointerLocal.filled id nodeTy a)

abbrev outer (m : Memory) (s : Site) (holes : Nat) :=
  Method.padded (Method.frame cls s.loc .none m) holes

variable {m out : Memory} {s : Site} {n : Node} {xs : List Node} {phase : Phase}
  {p : Program} {id : String} {holes : Nat} {k : Code} {vs : Stack} {a : Addr}

theorem Environment.nz (h : Environment m out s) : out.blocks.size ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Array.getElem?_eq_some_iff.mp h.self.present).choose)

theorem stable_save (h : Ready m s (n::xs) phase) (ok : phase = .live ∨ phase = .destroying)
    (env : Environment m out s) (space : out.blocks.size < 2^31)
    (ne : id ≠ "this") (pos : String) :
    Stable.Exec p (Source.localPtr id (Source.read pos)) out.enter (localPtr out id n.loc) :=
  PointerLocal.stable_declare space env.nz (((env.place ne _).inside h ok).stable_read pos)

theorem save (h : Ready m s (n::xs) phase) (ok : phase = .live ∨ phase = .destroying)
    (env : Environment m out s) (space : out.blocks.size < 2^31)
    (ne : id ≠ "this") (pos : String) :
    Exec p (Source.localPtr id (Source.read pos)) out.enter (localPtr out id n.loc) :=
  (stable_save h ok env space ne pos).plain

theorem Ready.headSlot (h : Ready m s (n::xs) phase) :
    Slot m s.field (s.member (.ptr n.loc)) 0 ptrTy .live (.ptr n.loc) := h.field

theorem stable_move_head (h : Ready m s (n::xs) phase) (ok : phase = .live ∨ phase = .destroying)
    (env : Environment m out s) (ne : id ≠ "this") (lhs rhs : String) :
    Stable.Exec p (Source.assign lhs (Source.head lhs) (Source.next rhs id))
      (localPtr out id n.loc) (localPtr (advance out s n xs) id n.loc) := by
  have inner := env.place ne (PointerLocal.filled id nodeTy n.loc)
  have node := (inner.ready h).first
  have read := node.stable_next (p := p) rhs id (PointerLocal.stable_read env.nz env.self.runtime)
  unfold localPtr advance
  rw [← PointerLocal.commute _ _ _ (env.slot h.headSlot)]
  exact (inner.inside h ok).stable_write lhs read

theorem move_head (h : Ready m s (n::xs) phase) (ok : phase = .live ∨ phase = .destroying)
    (env : Environment m out s) (ne : id ≠ "this") (lhs rhs : String) :
    Exec p (Source.assign lhs (Source.head lhs) (Source.next rhs id))
      (localPtr out id n.loc) (localPtr (advance out s n xs) id n.loc) :=
  (stable_move_head h ok env ne lhs rhs).plain

theorem dispose (node : NodeAt m n a) (id pos rhs : String) :
    Exec p (Source.dispose pos rhs id)
      (localPtr m id n.loc) (localPtr (erase m n) id n.loc) := by
  have ext : NodeAt (localPtr m id n.loc) n a := node.transport
    (fun _ own => PointerLocal.prior _ _ (Nat.lt_of_le_of_lt own.2 node.layout.bound))
    (PointerLocal.runtime _ _ node.data.runtime)
  have nz : m.blocks.size ≠ 0 := by have := node.layout.bound; omega
  unfold localPtr
  rw [← erase_place node.layout.bound]
  exact Exec.discard (ext.delete (PointerLocal.read nz node.data.runtime))

theorem leave_local :
    To p (.live (.leave :: k) vs (localPtr m id a)) (.live k vs (Method.padded m 1)) :=
  PointerLocal.stable_leave.to

theorem clear_step (h : Ready m s (n::xs) phase) (ok : phase = .live ∨ phase = .destroying)
    (space : m.blocks.size + 1 + holes < 2^31) :
    Exec p (.block Source.clearSteps) (outer m s holes).enter
      (outer (detach m s n xs) s (holes+1)).enter := by
  intro k vs
  have env := ((Environment.frame (arg := .none) h trivial).pad holes).enter
  have space' : (outer m s holes).enter.blocks.size < 2^31 := by
    simpa [outer,Method.Arg.cost] using space
  have ne : "d10" ≠ "this" := by decide
  refine Arguments.block.trans ?_
  refine (save h ok env space' ne "39:27" _ _).trans ?_
  refine (move_head h ok env ne "40:7" "40:14" _ _).trans ?_
  have update : advance (outer m s holes).enter s n xs =
      (outer (advance m s n xs) s holes).enter := by
    unfold advance outer
    rw [put_enter,put_pad ((Environment.frame (arg := .none) h trivial).slot h.headSlot),put_frame h.headSlot]
  rw [update]
  have preserved := ((Environment.frame (arg := .none) h.advance trivial).pad holes).enter
  have bound := h.held.layout.bound
  have held := h.held.transport (fun j own => preserved.prior j (Nat.lt_of_le_of_lt own.2 bound))
    preserved.self.runtime
  refine (dispose held "d10" "41:7" "41:14" _ _).trans ?_
  have lt : n.root+2 < (Method.frame cls s.loc .none (advance m s n xs)).blocks.size := by
    rw [frame_size]; omega
  rw [erase_enter,erase_pad lt,erase_frame bound rfl]
  exact leave_local

end Theseus.Library.IntList
