import RecurrenceFrame

/-! Guard and body of reverse_checksum, including the pointer effects
that precede the two synthesized updates in each iteration. -/
namespace Theseus.Tests.RecurrenceChecksum
open Framework Framework.VC Framework.Recurrence Logic Logic.Indexed Library Library.IntList
open RecurrenceCases RecurrenceSource

variable {m mid : Memory} {x : Node} {xs ys all : List Node} {e : Env all}
  {a : Index} {u : Point} {b : Block}

theorem guard (state : At e a m) :
    OrdinaryEval program checksum.guard m (boolean (!a.todo.isEmpty)) m := by
  refine OrdinaryEval.plain ?_
  apply NullTest.nonempty (Applications.Nodes.base state.turn.pending.chain)
    state.null rfl (fun _ _ => rfl)
  · exact eval_read (Eval.var state.head) state.turn.pending.field (by intro eq; cases eq)
  · exact Eval.cast Eval.lit (by decide) rfl

abbrev statements := checksum.earlier ++ checksum.pair.code

def redirect (m : Memory) (e : Env all) (x : Node) (xs ys : List Node) (b : Block) :=
  put (IntList.flip m e.site x xs ys) e.prev b (.ptr x.loc)

private theorem focus {tail : Addr} (seen : NodeAt m x tail) :
    NodeAt (localAt m x) x tail :=
  seen.transport (fun _ own => PointerLocal.prior _ _
    (Nat.lt_of_le_of_lt own.2 seen.layout.bound)) (PointerLocal.runtime _ _ seen.next.runtime)

/-- The old node remains available after advancing the head. The
previous-pointer slot cannot be either field being written. -/
theorem pointers (state : At e ⟨x::xs,ys,u⟩ m)
    (saved : Slot m e.prev b e.gen ptrTy .live (.ptr (top ys)))
    (away : ¬ footprint e.site ((x::xs) ++ ys) e.prev.block)
    (room : m.blocks.size < 2^31)
    (tail : Flow program checksum.pair.code (localAt (redirect m e x xs ys b) x) (localAt mid x)) :
    Exec program (.block statements) m (Method.padded mid 1) := by
  have h : Turn m e.site (x::xs) ys := state.turn
  have old := focus h.pending.first
  have moved := focus h.pending.held
  have early : Changes m (IntList.advance m e.site x xs) 0
      (footprint e.site ((x::xs) ++ ys)) :=
    Changes.write h.pending.headSlot _ (.inl e.site.ownsField)
  have step := h.flip_writes
  have ng : Guarded (IntList.advance m e.site x xs) := early.dead _ state.null
  have fg : Guarded (IntList.flip m e.site x xs ys) := step.dead _ state.null
  apply Flow.withPointer (a := x.loc) (mid := mid) room state.null.nz
  · exact eval_read (Eval.var state.head) (PointerLocal.slot _ _ h.pending.headSlot)
      (by intro eq; cases eq)
  apply Flow.next
  · apply Exec.discard
    refine eval_assign (readMember (PointerLocal.read state.null.nz h.pending.runtime)
      old.designate old.link old.next (by intro eq; cases eq))
      (Eval.var state.head) (PointerLocal.slot _ _ h.pending.headSlot)
  erw [PointerLocal.commute _ _ _ h.pending.headSlot]
  apply Flow.next
  · apply Exec.discard
    refine eval_assign (eval_read (Eval.var state.prev)
      (PointerLocal.slot _ _ (keep early away saved)) (by intro eq; cases eq))
      (Eval.member (Eval.dereference (PointerLocal.read ng.nz h.pending.advance.runtime)
        moved.designate) moved.link) (PointerLocal.slot _ _ h.pending.held.next)
  erw [PointerLocal.commute _ _ _ h.pending.held.next]
  apply Flow.next
  · apply Exec.discard
    refine eval_assign (PointerLocal.read fg.nz h.step.pending.runtime)
      (Eval.var state.prev) (PointerLocal.slot _ _ (keep step away saved))
  erw [PointerLocal.commute _ _ _ (keep step away saved)]
  exact tail

theorem body (state : At e ⟨x::xs,ys,u⟩ m) (inv : Balance all ⟨x::xs,ys,u⟩)
    (bound : all.length ≤ 65535) (room : m.blocks.size < 2^31) :
    ∃ out, CheckedExec program (.block statements) m out ∧
      At e ⟨xs,x::ys,checksum.pair.step u⟩ out ∧ Changes m out 1 e.writes := by
  obtain ⟨b,saved⟩ := state.saved
  have h : Turn m e.site (x::xs) ys := state.turn
  have incl : ∀ j, footprint e.site ((x::xs) ++ ys) j → footprint e.site all j :=
    fun j elt => elt.imp_right (fun mem => (inv.members j).mpr (inside_append.mp mem))
  have away := fun hit => e.prevOutside (incl _ hit)
  have changed := h.flip_writes.widen incl
  have afterFlip := keep changed e.prevOutside saved
  have afterPrev : Changes (IntList.flip m e.site x xs ys) (redirect m e x xs ys b) 0
      (fun j => j = e.prev.block) := Changes.write afterFlip _ rfl
  have before := keepSlots state.locals changed e.varsOutside
  have localSlots := keepSlots before afterPrev (by rintro _ w rfl; exact e.distinct w)
  obtain ⟨mid,path,live,effect⟩ := pairUnderNode localSlots inv.count (inv.limit bound) x
  have run := pointers state saved away room path
  let out := Method.padded mid 1
  have pad : Changes mid out 1 (fun _ => False) := Changes.holes mid 1 _
  have total : Changes m out 1 e.writes :=
    (((changed.widen (V := e.writes) (fun _ hit => .inl hit)).trans
      (afterPrev.widen (fun _ hit => .inr (.inl hit)))).trans
      (effect.widen (fun _ hit => .inr (.inr hit)))).trans (pad.widen (fun _ no => no.elim))
  have next := inv.preserve .next
  have turn := keepTurn next h.step afterPrev (by rintro _ hit rfl; exact e.prevOutside hit)
  have endTurn := keepTurn next turn effect (fun j hit w => e.varsOutside j w hit)
  have newSaved := keep effect e.distinct (afterFlip.after (w := .ptr x.loc) trivial)
  refine ⟨out,fun k vs _ => run k vs,⟨keepTurn next endTurn pad (fun _ _ no => no),
    total.dead _ state.null,lookup total state.head,lookup total state.prev,
    ⟨_,keep pad (fun no => no) newSaved⟩,keepSlots live pad (fun _ _ no => no)⟩,total⟩

end Theseus.Tests.RecurrenceChecksum
