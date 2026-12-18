import Theseus.RollbackEpisode

/-! Execution of leaf rollback [except.ctor]/3 and [except.terminate].
A snapshot of the remaining work is justified by the construction trace.
Induction on actual calls and body effects carries it across destruction. -/

namespace Theseus.RollbackTrace
open Memory

structure Queue (held : Nat → Prop) (m : Memory) (xs : List Ticket) : Prop where
  active : Ready m xs
  leaves : ∀ t ∈ xs, LeafAt m t
  locked : ∀ t ∈ xs, held t.addr.block
  separate : (xs.map (fun t => t.addr.block)).Nodup

/-- The memory at each entry is the one reached by executing the previous
destructor, including its writes, rather than a replay of the original store. -/
inductive Entries (p : Program) (mode : Policy) : State → List Ticket → State → Prop where
  | stop : Walk p mode s [] u → Entries p mode s [] u
  | cons : x.Eligible m →
      Walk p mode (.live (x.instr :: k) vs m) [.entered x] s →
      Walk p mode s [] t → Entries p mode t xs u →
      Entries p mode (.live (x.instr :: k) vs m) (x :: xs) u

variable {p : Program} {mode : Policy} {m out : Memory}
  {held : Nat → Prop} {parent : Addr} {old : ExceptionObject} {tail : Code}
  {x : Ticket} {xs : List Ticket} {k : Code} {vs : Stack}

theorem Entries.walk (h : Entries p mode s xs u) :
    Walk p mode s (xs.map Event.entered) u := by
  induction h with
  | stop walk => exact walk
  | cons _ call silent _ ih => exact call.trans (silent.trans ih)

private theorem refs (m : Memory) (fs : List Member) (onlyRefs : ∀ f ∈ fs, f.isRef = true) :
    m.fieldActions fs = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [show f :: fs = [f] ++ fs from rfl, fieldActions_append,
      fieldActions_reference _ _ (onlyRefs f (.head _)), ih (fun g hg => onlyRefs g (.tail _ hg))]
    rfl

private theorem leaf_exit {b : Block} {a : Addr}
    (present : m.blocks[a.block]? = some (some b)) (shape : LeafBlock b)
    (p : Program) (mode : Policy) (barrier : Bool) (k : Code) (vs : Stack) :
    Walk p mode (.live (.destroyMembers (.loc a) :: gated barrier k) vs m) []
      (.live k vs (m.finishDestruction (.loc a))) := by
  have none : m.memberActions (.loc a) = [] := by
    simp [memberActions, present, shape.2.2.1, refs m b.fields shape.2.2.2.2]
  have scheduled := Walk.single (p := p) (mode := mode)
    (Step.destroyMembers (m := m) (obj := .loc a) (k := gated barrier k) (vs := vs))
  simp only [none, List.map_nil, List.nil_append, observe] at scheduled
  have stop := Step.endObject (p := p) (mode := mode) (k := gated barrier k) (vs := vs)
    (objectEnd_iff.mpr (rfl : m.finishDestruction (.loc a) = _))
  refine scheduled.trans (w := []) ?_
  cases barrier
  · exact .cons stop .refl
  · exact .cons stop (.cons .barrier .refl)

/-- Only the current slot may change while the protected tail waits. -/
theorem Queue.pending (q : Queue held m (x :: xs))
    (frame : ∀ j, held j → j ≠ x.addr.block → ∀ c, m.blocks[j]? = some (some c) →
      out.blocks[j]? = some (some c)) :
    Queue held out xs := by
  have sep := List.nodup_cons.mp q.separate
  have keep : ∀ t ∈ xs, ∀ c, m.blocks[t.addr.block]? = some (some c) →
      out.blocks[t.addr.block]? = some (some c) := by
    intro t mem
    apply frame _ (q.locked t (.tail _ mem))
    exact fun e => sep.1 (List.mem_map.mpr ⟨t, mem, e⟩)
  refine ⟨?_, ?_, fun t mem => q.locked t (.tail _ mem), sep.2⟩
  · intro t mem
    obtain ⟨c, present, rest⟩ := q.active t (.tail _ mem)
    exact ⟨c, keep t mem _ present, rest⟩
  · intro t mem
    obtain ⟨ix, c, present, leaf⟩ := q.leaves t (.tail _ mem)
    exact ⟨ix, c, keep t mem _ present, leaf⟩

/-- A normal body retires exactly this generation. Pending sibling blocks
survive receiver binding, the entire intervening execution and retirement. -/
theorem Queue.returned (q : Queue held m (x :: xs))
    (call : Call p mode held x.dtor x.addr k vs m start ws called)
    (body : Body p mode held start ws called
      (.destroyMembers (.loc x.addr) :: gated barrier k) vs out) :
    let dead := out.finishDestruction (.loc x.addr)
    Walk p mode (.live (x.instr :: k) vs m) [.entered x] (.live start ws called) ∧
    Walk p mode (.live start ws called) [] (.live k vs dead) ∧
    (∃ b, dead.blocks[x.addr.block]? = some (some b) ∧
      b.phase = .ended ∧ b.generation = x.generation ∧ b.destructor = none) ∧
    Queue held dead xs := by
  have active := q.active x (.head _)
  have guarded := q.locked x (.head _)
  obtain ⟨dispatch, ⟨b, hb, shape, _, gen⟩, other⟩ :=
    call.enter guarded active (q.leaves x (.head _))
  obtain ⟨run, edit⟩ := body.run
  have still := edit.keep guarded hb
  obtain ⟨_, _, _, _, _, _, _, nz⟩ := active
  have retire := finish_member_spec still shape.1 nz .uninit
  refine ⟨dispatch, run.trans (leaf_exit still shape p mode barrier k vs),
    ⟨_, retire.2.1, rfl, gen, rfl⟩, q.pending ?_⟩
  intro j hold ne c present
  rw [retire.2.2.1 _ ne]
  exact edit.keep hold (other _ hold ne _ present)

/-- Entry of the throwing destructor counts. A second throw can escape
even on the last member, so its prefix need not be proper. -/
def Consumed (requested seen : List Ticket) : Option Memory → Prop
  | some _ => seen = requested
  | none => seen ≠ [] ∧ seen <+: requested

theorem Consumed.initial (h : Consumed xs seen result) : seen <+: xs := by
  cases result with
  | none => exact h.2
  | some => exact (show seen = xs from h) ▸ List.prefix_refl _

theorem Consumed.more (h : Consumed xs seen result) :
    Consumed (x :: xs) (x :: seen) result := by
  cases result with
  | some => exact congrArg (x :: ·) h
  | none =>
    obtain ⟨_, ys, eq⟩ := h
    exact ⟨by simp, ys, congrArg (x :: ·) eq⟩

/-- Derive the execution and all destructor-entry preconditions from the
actual calls and the construction snapshot. No destructor order, final
generation or observation is required of the body certificates. -/
theorem Episode.execute
    (h : Episode p mode held parent old tail k vs m result)
    (code : k = xs.map Ticket.instr ++ .endObject (.loc parent) :: .propagate old :: tail)
    (q : Queue held m xs) :
    ∃ seen, Entries p mode (.live k vs m) seen (endpoint old tail vs result) ∧
      Consumed xs seen result := by
  induction h generalizing xs with
  | finish =>
    cases xs with
    | cons => simp [Ticket.instr] at code
    | nil => exact ⟨[], .stop (.cons (.endObject (objectEnd_iff.mpr rfl)) .refl), rfl⟩
  | next call body _ ih =>
    cases xs with
    | nil => simp at code
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, Ticket.instr, List.cons.injEq,
        Instr.destroy.injEq, Value.loc.injEq] at code
      rcases code with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨enter, run, _, remain⟩ := q.returned call body
      obtain ⟨seen, path, consumed⟩ := ih rfl remain
      exact ⟨_, .cons (q.active x (.head _)) enter run path, consumed.more⟩
  | escape call body raised escapes =>
    cases xs with
    | nil => simp at code
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, Ticket.instr, List.cons.injEq,
        Instr.destroy.injEq, Value.loc.injEq] at code
      rcases code with ⟨⟨rfl, rfl⟩, rfl⟩
      have active := q.active x (.head _)
      have enter := (call.enter (q.locked x (.head _)) active (q.leaves x (.head _))).1
      have stop := Step.throw_during_unwind (p := p) (mode := mode) raised escapes
      exact ⟨[x], .cons active enter body.run.1 (.stop (.cons stop .refl)),
        by simp, xs, rfl⟩

/-- End-to-end rollback from a construction prefix. Every dispatched
generation was adopted, appears at most once (even by slot alone) and
is still live immediately before its own call. Normal completion
consumes them all. A second escaping exception terminates in the throwing
step, without running the remainder. -/
theorem Building.execution {guard : Code}
    (built : Building p mode parent owner start later done (.propagate old :: guard) vs m)
    (g : FailureGuard parent guard tail) (waiting : ∀ f ∈ later, Reserved m f)
    (protectedSlots : ∀ t ∈ done, held t.addr.block)
    {issued : Code} {stack : Stack} {store : Memory}
    (descent : Steps p mode 2 (.live (.propagate old :: guard) vs m) (.live issued stack store))
    (exec : Episode p mode held parent old tail issued stack store result) :
    ∃ seen, Walk p mode start (done.map Event.adopted ++ seen.map Event.entered)
        (endpoint old tail vs result) ∧
      Entries p mode (.live issued stack store) seen (endpoint old tail vs result) ∧
      Consumed done.reverse seen result ∧
      (seen.map (fun t => t.addr.block)).Nodup ∧ ∀ t ∈ seen, t ∈ done := by
  have checkpoint := (built.invariant.2.descent_iff waiting g).mp descent
  cases checkpoint
  obtain ⟨before, ready, unique⟩ := built.rollback g waiting
  have q : Queue held m done.reverse :=
    ⟨ready, built.leaves, fun t mem => protectedSlots t (List.mem_reverse.mp mem), unique⟩
  obtain ⟨seen, entries, consumed⟩ := exec.execute rfl q
  exact ⟨seen, before.trans entries.walk, entries, consumed,
    unique.sublist (consumed.initial.sublist.map _),
    fun t mem => List.mem_reverse.mp (consumed.initial.subset mem)⟩

end Theseus.RollbackTrace
