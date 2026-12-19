import Theseus.Library.IntList.ClearStep

/-! Successful pop uses an independent output reference. The read of the
payload and assignment to that reference both precede node deletion. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

abbrev popFrame (m : Memory) (s : Site) (a : Addr) := Method.frame cls s.loc (.ref "d6" a) m
abbrev popLocal (m : Memory) (s : Site) (a : Addr) (n : Node) :=
  localPtr (popFrame m s a) "d7" n.loc
def popped (m : Memory) (s : Site) (n : Node) (xs : List Node) :=
  Method.padded (detach m s n xs) 2

variable {m : Memory} {s : Site} {n : Node} {xs : List Node} {a : Addr}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  {g j : Nat} {b : Block} {v : Value}

theorem Ready.popped (h : Ready m s (n::xs)) : Ready (IntList.popped m s n xs) s xs :=
  h.detach.transport (fun _ mem => Object.holes_at (h.detach.layout.owned mem) _) h.runtime

theorem Ready.pop_freed (h : Ready m s (n::xs)) (own : n.owns j) :
    (IntList.popped m s n xs).blocks[j]? = some none :=
  (Object.holes_at (Array.getElem?_eq_some_iff.mp (h.released own)).choose _).trans (h.released own)

theorem popped.same (lt : j < m.blocks.size) (ne : s.field.block ≠ j) (outside : ¬ n.owns j) :
    (popped m s n xs).blocks[j]? = m.blocks[j]? :=
  (Object.holes_at (show j < (detach m s n xs).blocks.size by simpa using lt) _).trans
    (detach.same ne outside)

theorem popped.retired (lo : m.blocks.size ≤ j) (hi : j < (popped m s n xs).blocks.size) :
    (popped m s n xs).blocks[j]? = some none :=
  (Changes.holes (detach m s n xs) 2 (fun _ => False)).retired j (by simpa using lo) hi

theorem Ready.output (h : Ready m s xs) (away : ¬footprint s xs a.block) (w : Value) :
    Ready (put m a b w) s xs := by
  refine h.transport ?_ h.runtime
  intro j own
  have ne : a.block ≠ j := by rintro rfl; exact away own
  simp [put,ne]

private theorem pop_env (h : Ready m s xs) : Environment m (popFrame m s a) s :=
  Environment.frame h (by change "d6" ≠ "this"; decide)

private theorem copy (h : Ready m s (n::xs)) (slot : Slot m a b g .int .live v) :
    Exec p (Source.assign "22:5" (.var (Source.info "22:5" .int .lvalue) "d6")
      (.cast (Source.info "22:11" .int) "LValueToRValue"
        (Source.select "22:11" "d7" "d2" .int)) .int)
      (popLocal m s a n) (popLocal (put m a b (.num n.value)) s a n) := by
  have name : (popLocal m s a n).lookup "d6" = .ok (.loc a) := by
    simp [popLocal,localPtr,popFrame,PointerLocal.place,Method.frame,Method.scope,
      Method.Arg.names,Memory.lookup,List.findSome?,List.lookup]
    rfl
  have env := pop_env (a := a) h
  have inner := env.place (id := "d7") (by decide) (PointerLocal.filled "d7" nodeTy n.loc)
  have read := (inner.ready h).first.read_value (p := p) "22:11" "d7"
    (PointerLocal.read env.nz env.self.runtime)
  unfold popLocal localPtr popFrame
  rw [← put_frame slot,← PointerLocal.commute _ _ _ (env.slot slot)]
  exact Exec.discard (eval_assign read (Eval.var name) (inner.slot slot))

private theorem finish_pop :
    To p (.live (.jump .ret :: exitCode popName .bool k) (boolean true :: vs) (popLocal m s a n))
      (.live k (boolean true :: vs) (Method.padded m 2)) := by
  have no : (popLocal m s a n).actions = [] := by
    have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,popLocal,localPtr,PointerLocal.place,empty]
  refine (Arguments.jumpScope no).trans ?_
  unfold popLocal localPtr
  rw [PointerLocal.leave]
  refine To.step (u := .live (.leave :: .barrier :: k) (boolean true :: vs)
      (Method.padded (popFrame m s a) 1)) rfl rfl ?_
  exact (Method.leave_padded rfl 1).trans barrier

private theorem pop_tail (h : Ready m s (n::xs)) :
    To p (.live ((Source.popSuccess.drop 2).map Instr.exec ++ exitCode popName .bool k) vs
      (popLocal m s a n)) (.live k (boolean true :: vs) (popped m s n xs)) := by
  have env := pop_env (a := a) h
  refine (move_head h (.inl rfl) env (id := "d7") (by decide) "23:5" "23:12" _ _).trans ?_
  unfold advance popFrame
  rw [put_frame h.headSlot]
  have bound := h.held.layout.bound
  have after := pop_env (a := a) h.advance
  have held := h.held.transport (fun j own => after.prior j (Nat.lt_of_le_of_lt own.2 bound))
    after.self.runtime
  refine (dispose held "d7" "24:5" "24:12" _ _).trans ?_
  unfold popFrame
  rw [erase_frame bound rfl]
  exact (Arguments.ret Eval.lit).trans finish_pop

theorem pop_success (link : Header.Linked library p) (h : Ready m s (n::xs)) (guard : Guarded m)
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 ≤ 2^31) (slot : Slot m a b g .int .live v)
    (away : ¬footprint s (n::xs) a.block) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live k (boolean true :: vs) (popped (put m a b (.num n.value)) s n xs)) := by
  refine (pop_start link h guard hd dispatch (by omega) ⟨_,slot.element⟩).trans ?_
  refine (To.choose (b := false) rfl).trans ((Exec.skip _ _).trans ?_)
  have env := pop_env (a := a) h
  have room : (popFrame m s a).blocks.size < 2^31 := by
    simp only [popFrame,frame_size,Method.Arg.cost]
    omega
  refine (save h (.inl rfl) env room (id := "d7") (by decide) "21:25" _ _).trans ?_
  exact (copy h slot _ _).trans (pop_tail (h.output away _))

end Theseus.Library.IntList
