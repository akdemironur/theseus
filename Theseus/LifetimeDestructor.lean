import Theseus.LifetimeCommon

/-! One automatic destructor invocation. Its caller supplies the proof for
the traversal of the surviving member tree. On an escaping exception the
caller's continuation is never needed. -/
namespace Theseus.Lifetime
open RollbackTrace

variable {p : Program} {g : Addr} {m out : Memory} {x : Debt} {q : Queue}
  {k : Code} {allow : Bool} {n : String} {a : Addr}

private def started (m : Memory) (x : Debt) : Memory :=
  {m with blocks := m.blocks.setIfInBounds x.addr.block (some {x.block with phase := .destroying})}

private theorem start_heap (w : World p g m (x :: q)) : Heap (started m x) :=
  w.heap.set (w.pending.get x (.head _)) rfl (by constructor <;> rfl)

private theorem begin_shared (w : World p g m (x :: q)) : Shared g (started m x) := by
  obtain ⟨b, slot, rest⟩ := w.shared.present
  have sep : x.addr.block ≠ g.block := by
    intro eq
    exact w.apart (eq ▸ mem_id (x := x) (.head _))
  exact ⟨w.shared.nonnull, w.shared.index, b, by simpa [started, sep] using slot, rest⟩

private theorem call_frame (n : String) (a : Addr) (h : Shared g m) :
    Frame g m (callFrame m n a) := by
  have keep (j : Nat) (b : Block) (present : m.blocks[j]? = some (some b)) :
      (callFrame m n a).blocks[j]? = some (some b) := by
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    simpa [callFrame, Array.getElem?_push, Nat.ne_of_lt lt] using present
  obtain ⟨b, slot, rest⟩ := h.present
  exact ⟨fun j _ => keep j, ⟨h.nonnull, h.index, b, keep _ _ slot, rest⟩, by simp [callFrame],
    fun hp => hp.push rfl (by simp [IsRecord,thisBlock])⟩

/-- Even if a local handler allocated a later exception, the receiver to
retire is still the cell at the original allocation frontier. -/
private theorem return_frame (h : Shared g m) (f : Frame g (callFrame m n a) out)
    (sc : out.scopes = (callFrame m n a).scopes) :
    Frame g m out.leave ∧ out.leave.scopes = m.scopes ∧
    out.leave.blocks.size = out.blocks.size := by
  obtain ⟨_, earlier, _⟩ := h.present
  have fresh := Ne.symm (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp earlier).choose)
  have ptr := f.keep m.blocks.size fresh (thisBlock n a) (by simp [callFrame])
  have scope : out.scopes = thisScope m.blocks.size :: m.scopes := sc
  have total := (call_frame n a h).trans f
  rw [leave_this scope rfl ptr]
  obtain ⟨b, slot, rest⟩ := f.shared.present
  refine ⟨⟨?_, ⟨h.nonnull, h.index, b, ?_, rest⟩, by simpa using total.grows,
    fun hp => (total.heap hp).clear ptr rfl (by simp [IsRecord,thisBlock])⟩, rfl, by simp⟩
  · intro j other b present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    simpa [Ne.symm (Nat.ne_of_lt lt)] using total.keep j other b present
  · simpa [fresh] using slot

private theorem preserved (w : World p g m (x :: q)) (f : Frame g (started m x) out) :
    Pending out q := by
  apply w.pending.tail.preserve
  intro y hy
  have other : y.addr.block ≠ g.block := by
    intro eq
    exact w.apart (.tail _ (eq ▸ mem_id hy))
  have sep : x.addr.block ≠ y.addr.block := by
    intro eq
    apply (List.nodup_cons.mp w.pending.distinct).1
    change x.addr.block ∈ ids q
    rw [eq]
    exact mem_id hy
  apply f.keep _ other
  simpa [started, sep] using w.pending.tail.get y hy

private theorem restored (w : World p g m (x :: q)) (f : Frame g (started m x) out)
    (sc : out.scopes = m.scopes) (size : out.blocks.size ≤ m.blocks.size + 2) :
    World p g out q ∧ Shift g m out [x] ∧
    out.blocks[x.addr.block]? = some (some {x.block with phase := .destroying}) := by
  refine ⟨⟨f.shared, ?_, ?_, w.helperFn, preserved w f, fun mem => w.apart (.tail _ mem),
    f.heap (start_heap w)⟩,
    ⟨?_, sc, by simpa [started] using f.grows, size⟩, ?_⟩
  · simpa only [Memory.lookup, sc] using w.lookup
  · simpa only [Memory.inConstant, Memory.constantFloor, sc] using w.runtime
  · intro j away distinct b slot
    have other : x.addr.block ≠ j := fun eq => distinct (eq ▸ mem_id (.head _))
    exact f.keep _ away _ (by simpa [started, other] using slot)
  · have sep : x.addr.block ≠ g.block := fun eq => w.apart (eq ▸ mem_id (.head _))
    have lt := (Array.getElem?_eq_some_iff.mp (w.pending.get x (.head _))).choose
    exact f.keep _ sep _ (by simp [started, lt])

private theorem escape_call (x : Debt) (pending : Pending out q)
    (heap : Heap out) (active : out.blocks[x.addr.block]? = some (some {x.block with phase := .destroying}))
    (methodFound : ∃ n e, p.funcs.find? (·.name == x.dtor) = some (method x.dtor n (dbody e true)))
    (escapes : ∀ ex, EscapesCleanup ex k) (runtime : out.inConstant = false)
    (room : out.blocks.size < 2^31) :
    Safe p true q (.live (.exec throwStmt :: .endCall x.dtor .void :: .drop ::
      .destroyMembers (.loc x.addr) :: k) [] out) := by
  refine .silent (pending.protect heap) .discard rfl rfl ?_
  refine .silent (pending.protect heap) .raise rfl rfl ?_
  refine .silent (pending.protect heap) .lit rfl rfl ?_
  refine .escape pending heap ⟨x,k,rfl,active,methodFound,escapes⟩ ?_
  apply Step.throw_during_unwind (.scalar runtime (by simp) (allocate_exception room))
  exact .past trivial (.past trivial (.past trivial (.past trivial (escapes _))))

/-- A second exception crossing the suspended propagation terminates
in the actual throw step. Otherwise a normal return retains a destroying
owner and the unchanged obligations of every other pending object. -/
theorem destructor (world : World p g m (x :: q)) (desc : Describes p allow x)
    (armed : Armed allow k) (room : m.blocks.size + 3 ≤ 2^31)
    (next : ∀ out, World p g out q → Shift g m out [x] →
      out.blocks[x.addr.block]? = some (some {x.block with phase := .destroying}) →
      Safe p true q (.live (.destroyMembers (.loc x.addr) :: k) [] out)) :
    Safe p true (x :: q) (.live (x.ticket.instr :: k) [] m) := by
  obtain ⟨n, e, escape, ty, allowed, func⟩ := desc.func
  obtain ⟨nz, ix, named, live, _, one, _⟩ := world.pending.valid x (.head _)
  have slot := world.pending.get x (.head _)
  have lt := (Array.getElem?_eq_some_iff.mp slot).choose
  let called := callFrame (started m x) n x.addr
  let rest : Code := .endCall x.dtor .void :: .drop :: .destroyMembers (.loc x.addr) :: k
  have launch : Step p .fixed (.live (x.ticket.instr :: k) [] m)
      (.live (.exec (dbody e escape) :: rest) [] called) :=
    .destroy (autoDestroy_iff.mpr (auto_destroy (a := x.addr) k [] named func desc.ordinary
      world.runtime (by omega) nz slot ix (by omega) desc.plain desc.single ty live desc.due))
  have size : called.blocks.size = m.blocks.size + 1 := by simp [called, callFrame, started]
  have inside : Frame g (started m x) called := call_frame n x.addr (begin_shared world)
  have entry : called.blocks[x.addr.block]? = some (some {x.block with phase := .destroying}) := by
    simp [called, callFrame, started, Array.getElem?_push, Nat.ne_of_lt lt, lt]
  refine .enter world.pending world.heap launch ?_ ⟨_,_,_,rfl,entry⟩ ?_
  · simp [RollbackTrace.observe, RollbackTrace.Ticket.instr, Debt.ticket, slot, entry, named, live]
    decide
  have pending := preserved world inside
  have heap := inside.heap (start_heap world)
  refine .silent (pending.protect heap) .seq rfl rfl ?_
  have access : called.lookup "g" = .ok (.loc g) := world.lookup
  have runtime : called.inConstant = false := world.runtime
  obtain ⟨out, run, changed, sc, bound⟩ := effects_run e
    (.exec (if escape then throwStmt else .skip) :: rest) [] inside.shared access
    runtime (by omega) world.helperFn
  refine Safe.before (run.mono ?_) ?_
  · rintro _ ⟨_, _, _, rfl, f, plain⟩
    exact ⟨(preserved world (inside.trans f)).protect (f.heap heap), plain⟩
  have after := preserved world (inside.trans changed)
  have afterHeap := changed.heap heap
  cases escape with
  | true =>
    have runtime' : out.inConstant = false := by
      simpa only [Memory.inConstant, Memory.constantFloor, sc] using runtime
    exact escape_call x after afterHeap
      (changed.keep _ (fun eq => world.apart (eq ▸ mem_id (x:=x) (.head _))) _ entry)
      ⟨_,_,func⟩ (armed (allowed rfl)) runtime' (by omega)
  | false =>
    obtain ⟨returned, scopes, same⟩ := return_frame (begin_shared world) changed sc
    obtain ⟨valid, shift, present⟩ := restored world returned scopes (by omega)
    refine .silent (after.protect afterHeap) .skip rfl rfl ?_
    refine .silent (after.protect afterHeap) .fall rfl rfl ?_
    rw [fallthrough, desc.named]
    refine .silent (after.protect afterHeap) .leave rfl rfl ?_
    have scope : out.scopes = thisScope (started m x).blocks.size :: m.scopes := sc
    rw [cleanup_empty scope rfl]
    refine .silent (after.protect afterHeap) .expire rfl rfl ?_
    exact .silent valid.protect .drop rfl rfl (next _ valid shift present)

end Theseus.Lifetime
