import Theseus.LifetimeDrain
import Theseus.LifetimeMain

/-! The complete object. Only the successful path installs the lexical
destructor. Both paths release storage with the core `endObject` rule. -/

namespace Theseus.Lifetime

variable {a g : Addr} {n : String} {b : Block} {xs : Actions} {m : Memory}
  {q : Queue} {p : Program} {ex : ExceptionObject}

private theorem release_root (present : m.blocks[a.block]? = some (some b))
    (kind : b.storage = .auto) :
    ObjectEnd m (.loc a) (m.endRecord (.loc a)) := by
  apply ObjectEnd.release
  rintro x c eq here
  cases eq
  rw [present] at here
  cases here
  rw [kind]
  decide

theorem root_failure (w : World p g m [])
    (sc : m.scopes = [rootScope n a, sharedScope g])
    (present : m.blocks[a.block]? = some (some b))
    (kind : b.storage = .auto) (phase : b.phase = .constructing) (recB : IsRecord b)
    (no : exceptionDtor m ex = none) :
    Safe p true [] (.live (.endObject (.loc a) :: .propagate ex :: rootK n a) [] m) := by
  refine .silent w.protect (.endObject (release_root present kind)) rfl ⟨_,_,rfl,present,.inl phase,recB⟩ ?_
  exact main_failed (m := m.endRecord (.loc a)) sc
    (m.endRecord_tombstone a (Array.getElem?_eq_some_iff.mp present).choose)
    (exceptionDtor_after_end no a) (w.heap.release present recB kind)

theorem root_success (w : World p g m q)
    (sc : m.scopes = [rootScope n a, sharedScope g])
    (ne : g.block < a.block) (ix : a.index = 0)
    (present : m.blocks[a.block]? = some (some b))
    (kind : b.storage = .auto) (pos : b.position = none) (gen : b.generation = 0)
    (size : b.size = 1) (phase : b.phase = .constructing) (fresh : b.destructor = none)
    (desc : Describes p false ⟨a,dtor n,{b with phase := .live, scalarPrefix := none}⟩)
    (act : Matches q b.fields xs) (forest : Forest p false q xs)
    (room : m.blocks.size + 3 * (q.length + 1) ≤ 2^31) :
    Safe p false q (.live (.register (dtor n) (.loc a) :: rootK n a) [] m) := by
  let x : Debt := ⟨a, dtor n, {b with phase := .live, scalarPrefix := none}⟩
  let out := m.onExit x.dtor (.loc a)
  have sc' : out.scopes = [registeredScope n a x.dtor, sharedScope g] := by
    simp [out, Memory.onExit, sc, Memory.schedule, rootScope, registeredScope]
  have blocks : out.blocks = m.blocks.setIfInBounds a.block (some x.block) := by
    simp only [out, Memory.onExit, sc, Memory.markLive, present, phase]
    rfl
  have here : out.blocks[a.block]? = some (some x.block) := by
    simp [blocks, (Array.getElem?_eq_some_iff.mp present).choose]
  have keep (j : Nat) (away : j ≠ a.block) : out.blocks[j]? = m.blocks[j]? := by
    simp [blocks, Ne.symm away]
  have valid : x.Valid := by
    refine ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt ne), ix, ?_, rfl, gen, size, .inr ⟨kind,fresh,pos⟩⟩
    simp [x, dtor]
  have apart : a.block ∉ ids q :=
    w.pending.avoid present (.inl (by rw [phase]; decide))
  have ready : Pending out (x :: q) := by
    refine ⟨List.nodup_cons.mpr ⟨apart, w.pending.distinct⟩, ?_, ?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact valid
      · exact w.pending.valid _ mem
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here
      · exact (keep _ (fun eq => apart (eq ▸ mem_id mem))).trans (w.pending.get _ mem)
  have world : World p g out (x :: q) := by
    refine ⟨?_, ?_, ?_, w.helperFn, ready, ?_, w.heap.set present blocks (by constructor <;> rfl)⟩
    · obtain ⟨nz, index, c, hg, rest⟩ := w.shared
      exact ⟨nz, index, c, (keep _ (Nat.ne_of_lt ne)).trans hg, rest⟩
    · rw [Memory.lookup, sc']; rfl
    · rw [Memory.inConstant, Memory.constantFloor, sc']; rfl
    · exact fun mem => (List.mem_cons.mp mem).elim (Nat.ne_of_lt ne) w.apart
  have count : out.blocks.size = m.blocks.size := by simp [blocks]
  have path := main_registered (p := p) q g n ready world.heap sc'
  refine .publish (x := x) w.pending w.heap kind ⟨_,present,phase,rfl⟩ .register
    ⟨_,_,_,path.mono (fun _ _ => trivial)⟩ (Safe.before path ?_)
  refine destructor (m := out) world desc (by intro h; contradiction) (by omega) ?_
  intro mid active shift current
  obtain ⟨ty,_,_,tag,_⟩ := desc.func
  have recB : IsRecord {x.block with phase := .destroying} := ⟨ty, tag⟩
  refine member_schedule (a := a) current (.inr rfl) recB desc.plain (act mid active.pending) active ?_
  have active' : World p g mid (q ++ []) := by simpa using active
  rw [← List.append_nil q]
  refine forest.drain active' (by intro h; contradiction) ?_ ?_
  · have cost : mid.blocks.size ≤ out.blocks.size + 2 := shift.bound
    omega
  · intro final done moved
    have same := moved.keep _ (Nat.ne_of_gt ne) apart _ current
    refine .silent done.protect (.endObject (release_root (a := a) same kind)) rfl ⟨_,_,rfl,same,.inr rfl,recB⟩ ?_
    exact main_normal (m := final.endRecord (.loc a))
      (moved.scopes.trans (shift.scopes.trans sc')) (done.heap.release (a := a) same recB kind)

end Theseus.Lifetime
