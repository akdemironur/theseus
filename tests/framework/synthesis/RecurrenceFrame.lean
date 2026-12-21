import RecurrenceChecksum

/-! Frame the selected pair by the actual pointer local. The local must
still be the last block, with its old contents, identity and scope, when
the body exits. This is derived from the pair's Changes certificate. -/
namespace Theseus.Tests.RecurrenceChecksum
open Framework Framework.Recurrence Logic Logic.Indexed Library Library.IntList
open RecurrenceCases RecurrenceSource

variable {m out : Memory} {a : Addr} {b : Block} {g cost : Nat} {t : Ty} {v : Value}
  {W : Nat → Prop} {h : Slots} {u : Point} {x : Node} {xs ys all : List Node}

theorem keep (effect : Changes m out cost W) (away : ¬ W a.block)
    (slot : Slot m a b g t .live v) : Slot out a b g t .live v :=
  slot.transport (effect.same _ (Array.getElem?_eq_some_iff.mp slot.present).choose away)
    (effect.runtime slot.runtime)

theorem lookup {id : String} (effect : Changes m out cost W) (found : m.lookup id = .ok (.loc a)) :
    out.lookup id = .ok (.loc a) := by
  simpa only [Memory.lookup,effect.scopes] using found

theorem keepSlots (live : h.Live checksum.pair u m) (effect : Changes m out cost W)
    (away : ∀ j, h.writes j → ¬ W j) : h.Live checksum.pair u out := by
  obtain ⟨b,s⟩ := live.x
  obtain ⟨c,t⟩ := live.y
  exact ⟨live.different,lookup effect live.count,lookup effect live.sum,
    ⟨b,keep effect (away _ (.inl rfl)) s⟩,⟨c,keep effect (away _ (.inr rfl)) t⟩⟩

theorem keepTurn {s : Site} {z : Index} (balance : Balance all z) (turn : Turn m s z.todo z.done)
    (effect : Changes m out cost W) (away : ∀ j, footprint s all j → ¬ W j) :
    Turn out s z.todo z.done := by
  have rt := effect.runtime turn.pending.runtime
  refine ⟨turn.pending.transport ?_ rt,turn.complete.transport ?_ rt,turn.sep,turn.apart,turn.distinct⟩
  · intro j mem
    exact effect.same _ (turn.pending.layout.owned mem) (away j (mem.imp_right
      (fun h => (balance.members j).mpr (.inl h))))
  · rintro j ⟨n,hn,own⟩
    exact effect.same _ (Nat.lt_of_le_of_lt own.2 (turn.complete.layout n hn).bound)
      (away j (.inr ((balance.members j).mpr (.inr ⟨n,hn,own⟩))))

abbrev localAt (m : Memory) (x : Node) := savedPtr m "d18" nodeTy x.loc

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

theorem pairUnderNode {k : Nat} (live : h.Live checksum.pair u m)
    (inv : checksum.pair.Closed RecurrenceCases.zero k u) (bound : k < 65535) (x : Node) :
    ∃ mid, Flow program checksum.pair.code (localAt m x) (localAt mid x) ∧
      h.Live checksum.pair (checksum.pair.step u) mid ∧ Changes m mid 0 h.writes := by
  obtain ⟨b,s⟩ := live.x
  obtain ⟨c,t⟩ := live.y
  have lt := (Array.getElem?_eq_some_iff.mp s.present).choose
  have ly := (Array.getElem?_eq_some_iff.mp t.present).choose
  have inside : h.Live checksum.pair u (localAt m x) :=
    ⟨live.different,live.count,live.sum,⟨b,PointerLocal.slot _ _ s⟩,⟨c,PointerLocal.slot _ _ t⟩⟩
  obtain ⟨_,out,run,_⟩ := checksumStep inv bound inside
  obtain ⟨mid,rfl,effect⟩ := peel run.footprint (by unfold Slots.writes; omega)
  obtain ⟨b',s'⟩ := run.live.x
  obtain ⟨c',t'⟩ := run.live.y
  have size : mid.blocks.size = m.blocks.size := effect.size
  refine ⟨mid,run.path,⟨live.different,lookup effect live.count,lookup effect live.sum,
    ⟨b',s'.transport ?_ (effect.runtime s.runtime)⟩,⟨c',t'.transport ?_ (effect.runtime t.runtime)⟩⟩,effect⟩
  · exact (PointerLocal.prior _ _ (by omega : h.counter.block < mid.blocks.size)).symm
  · exact (PointerLocal.prior _ _ (by omega : h.total.block < mid.blocks.size)).symm

end Theseus.Tests.RecurrenceChecksum
