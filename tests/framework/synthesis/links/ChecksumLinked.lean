import RecurrencePhysical

/-! Generalize the pair-under-local and pointer step of RecurrenceFrame
and RecurrencePhysical to an arbitrary program. This recovers the same
physical body with the caller linked, without a fixed-program call rule. -/
namespace Theseus.Tests.SumSteps
open Framework Framework.VC Framework.Recurrence Logic Logic.Indexed Library Library.IntList
open RecurrenceCases RecurrenceChecksum

variable {p : Program}
section
variable {m out : Memory} {W : Nat → Prop} {h : Slots} {u : Point}

private theorem peel {id : String} {tmp : Block}
    (effect : Changes (PointerLocal.place m id tmp) out 0 W)
    (fresh : ¬ W m.blocks.size) :
    ∃ mid, out = PointerLocal.place mid id tmp ∧ Changes m mid 0 W := by
  have size : out.blocks.size = m.blocks.size + 1 := by
    simp only [effect.size,PointerLocal.place,Array.size_push,Nat.add_zero]
  have last := effect.same _ (by simp [PointerLocal.place]) fresh
  have scope := effect.scopes
  rcases out with ⟨blocks,scopes⟩
  change blocks.size = _ at size
  obtain ⟨prior,top,rfl⟩ := Array.exists_push_of_size_eq_add_one size
  have len : prior.size = m.blocks.size := by simpa using size
  change (prior.push top)[m.blocks.size]? = (m.blocks.push (some tmp))[m.blocks.size]? at last
  have eq : top = some tmp := by
    rw [Array.getElem?_push,Array.getElem?_push,len] at last
    simpa using last
  subst top
  let mid : Memory := ⟨prior,m.scopes⟩
  have same : mid.blocks.size = m.blocks.size := len
  have restore : (⟨prior.push (some tmp),scopes⟩ : Memory) = PointerLocal.place mid id tmp := by
    change scopes = _ at scope
    simp only [PointerLocal.place,PointerLocal.addr,same,scope]
    rfl
  rw [restore] at effect
  refine ⟨mid,restore,rfl,same,by omega,?_,?_,?_⟩
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    rw [← PointerLocal.prior id tmp (show j < mid.blocks.size by omega)]
    exact effect.dead _ ((PointerLocal.prior _ _ lt).trans dead)
  · intro j b present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    rw [← PointerLocal.prior id tmp (show j < mid.blocks.size by omega)]
    exact effect.shape _ _ ((PointerLocal.prior _ _ lt).trans present)
  · intro j lt outside
    rw [← PointerLocal.prior id tmp (show j < mid.blocks.size by omega),
      ← PointerLocal.prior id tmp lt]
    exact effect.same _ (by simp only [PointerLocal.place,Array.size_push]; omega) outside

theorem checkedPair {k : Nat} (live : h.Live checksum.pair u m)
    (inv : checksum.pair.Closed RecurrenceCases.zero k u) (bound : k < 65535) (x : Node) :
    ∃ mid, Flow p checksum.pair.code (localAt m x) (localAt mid x) ∧
      h.Live checksum.pair (checksum.pair.step u) mid ∧ Changes m mid 0 h.writes := by
  obtain ⟨b,s⟩ := live.x
  obtain ⟨c,t⟩ := live.y
  have lt := (Array.getElem?_eq_some_iff.mp s.present).choose
  have ly := (Array.getElem?_eq_some_iff.mp t.present).choose
  have inside : h.Live checksum.pair u (localAt m x) :=
    ⟨live.different,live.count,live.sum,⟨b,PointerLocal.slot _ _ s⟩,⟨c,PointerLocal.slot _ _ t⟩⟩
  obtain ⟨out,run⟩ := Slots.execute (p:=p) inside (checksumSafe inv bound)
  obtain ⟨mid,rfl,effect⟩ := peel run.footprint (by unfold Slots.writes; omega)
  obtain ⟨b',s'⟩ := run.live.x
  obtain ⟨c',t'⟩ := run.live.y
  have size : mid.blocks.size = m.blocks.size := effect.size
  refine ⟨mid,run.path,⟨live.different,lookup effect live.count,lookup effect live.sum,
    ⟨b',s'.transport ?_ (effect.runtime s.runtime)⟩,⟨c',t'.transport ?_ (effect.runtime t.runtime)⟩⟩,effect⟩
  · exact (PointerLocal.prior _ _ (by omega : h.counter.block < mid.blocks.size)).symm
  · exact (PointerLocal.prior _ _ (by omega : h.total.block < mid.blocks.size)).symm

end

variable {m mid : Memory} {x : Node} {xs ys all : List Node} {e : Env all}
  {a : Index} {u : Point} {b : Block}

theorem checkGuard (state : At e a m) :
    OrdinaryEval p checksum.guard m (boolean (!a.todo.isEmpty)) m := by
  refine OrdinaryEval.plain ?_
  apply NullTest.nonempty (Applications.Nodes.base state.turn.pending.chain)
    state.null rfl (fun _ _ => rfl)
  · exact eval_read (Eval.var state.head) state.turn.pending.field (by intro eq; cases eq)
  · exact Eval.cast Eval.lit (by decide) rfl

private theorem focus {tail : Addr} (seen : NodeAt m x tail) :
    NodeAt (localAt m x) x tail :=
  seen.transport (fun _ own => PointerLocal.prior _ _
    (Nat.lt_of_le_of_lt own.2 seen.layout.bound)) (PointerLocal.runtime _ _ seen.next.runtime)

/-- The old node remains available after advancing the head. The
previous-pointer slot cannot be either field being written. -/
theorem setLinks (state : At e ⟨x::xs,ys,u⟩ m)
    (saved : Slot m e.prev b e.gen ptrTy .live (.ptr (top ys)))
    (away : ¬ footprint e.site ((x::xs) ++ ys) e.prev.block)
    (room : m.blocks.size < 2^31)
    (tail : Flow p checksum.pair.code (localAt (redirect m e x xs ys b) x) (localAt mid x)) :
    Exec p (.block statements) m (Method.padded mid 1) := by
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

theorem iteration (state : At e ⟨x::xs,ys,u⟩ m) (inv : Balance all ⟨x::xs,ys,u⟩)
    (bound : all.length ≤ 65535) (room : m.blocks.size < 2^31) :
    ∃ out, CheckedExec p (.block statements) m out ∧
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
  obtain ⟨mid,path,live,effect⟩ := checkedPair (p:=p) localSlots inv.count (inv.limit bound) x
  have run := setLinks state saved away room path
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

end Theseus.Tests.SumSteps
