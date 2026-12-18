import Theseus.LifetimeOrder
import Theseus.LifetimeEffects
import Theseus.LexicalCleanup

/-! Composition with the lexical replacement theory. The incoming history
and, for a retry, the incoming checked member tree remain hypotheses.
The intervening effect block needs no trace or stepwise frame premises. -/

namespace Theseus.Lifetime.Replacement
open Memory Lexical

/-- The shared scalar was allocated before the complete record. Owned
descendants necessarily have later indices. References may alias g. -/
structure Context (p : Program) (g : Addr) (m : Memory) (key : ClassKey) : Prop where
  shared : Shared g m
  earlier : g.block < key.addr.block
  lookup : m.lookup "g" = .ok (.loc g)
  runtime : m.inConstant = false
  room : m.blocks.size < 2^31
  helperFn : p.funcs.find? (·.name == helper.name) = some helper

def Stable (g : Addr) (m : Memory) (key : ClassKey) (now : Block) (s : State) : Prop :=
  ∃ k vs out, s = .live k vs out ∧ Frame g m out ∧ out.blocks[key.addr.block]? = some (some now)

/-- Control can move inside the body, even into a helper or catch clause.
On return the original owning scope and action are both still present. -/
structure Preserves (p : Program) (g : Addr) (key : ClassKey) (original : Block)
    (es : List Lexical.Event) (e : Effect) (k : Code) (vs : Stack)
    (m out : Memory) (now : Block) : Prop where
  path : Path p (Stable g m key now) (.live (.exec (effects e) :: k) vs m) [] (.live k vs out)
  root : out.blocks[key.addr.block]? = some (some now)
  current : Current original es now
  frame : Frame g m out
  scopes : out.scopes = m.scopes
  retained : ∃ s outer, Retained s outer out ∧ key.addr.block ∈ s.owned ∧
    (key.dtor, Value.loc key.addr) ∈ s.exits

variable {p : Program} {mode : Policy} {first : Point} {g : Addr} {key : ClassKey}
  {original now : Block} {e : Effect} {es : List Lexical.Event} {k : Code} {vs : Stack}
  {m out : Memory} {children : List Nat} {i : Info} {loc : String}

theorem effects_retained
    (owner : Owner p key first.mem original)
    (hist : Lexical.History p mode key first es ⟨.exec (effects e) :: k, vs, m⟩)
    (ctx : Context p g m key) :
    ∃ out now, Preserves p g key original es e k vs m out now ∧
      Lexical.History p mode key first es ⟨k, vs, out⟩ := by
  obtain ⟨now, old, current⟩ := hist.current owner.present owner.live owner.clear owner.nontrivial
  obtain ⟨out, path, frame, scopes, _, extend⟩ := effects_history e k vs ctx.shared ctx.lookup
    ctx.runtime ctx.room ctx.helperFn
  have updated := extend (key := key) (Nat.ne_of_gt ctx.earlier)
    (Array.getElem?_eq_some_iff.mp old).choose hist
  obtain ⟨s, outer, _, owns, owed, atEnd⟩ := owner.registration (first := first)
  have keep {t : Memory} (f : Frame g m t) :
      t.blocks[key.addr.block]? = some (some now) := f.keep _ (Nat.ne_of_gt ctx.earlier) _ old
  refine ⟨out, now, ⟨path.mono ?_, keep frame, current, frame, scopes,
    s, outer, (atEnd updated).1, owns, owed⟩, updated⟩
  rintro _ ⟨_, _, _, rfl, f, _⟩
  exact ⟨_, _, _, rfl, f, keep f⟩

private theorem path_cut {s t u : State} {P : State → Prop} {w : List RollbackTrace.Event}
    (h : Path p P s w u) (done : P u) (pre : Reaches p mode s t) :
    P t ∨ Reaches p mode u t := by
  induction pre generalizing w with
  | refl =>
    cases h with
    | refl => exact .inl done
    | cons ok => exact .inl ok
  | cons st rest ih =>
    cases h with
    | refl => exact .inr (.cons st rest)
    | cons _ edge d more =>
      cases fixed_deterministic edge (d.fixed st)
      exact ih more

/-- Any path has either stopped in this body (including its return
boundary), or already passed through the same restored store. The phase
and generation at an interruption are those of the incoming history. -/
theorem Preserves.cut {t : State} (h : Preserves p g key original es e k vs m out now)
    (pre : Reaches p mode (.live (.exec (effects e) :: k) vs m) t) :
    (Stable g m key now t ∧ now.generation = original.generation + es.countP Lexical.Event.reservation ∧
      (now.phase = .live ↔ Published es)) ∨ Reaches p mode (.live k vs out) t := by
  have last : Stable g m key now (.live k vs out) := ⟨_, _, _, rfl, h.frame, h.root⟩
  exact (path_cut h.path last pre).imp_left fun before =>
    ⟨before, h.current.generation, h.current.published⟩

/-- Reaching the implicit call without repairing a retired generation
still has the unique modeled diagnostic after all admitted effects. -/
theorem effects_gap {s : Scope} {ss : List Scope}
    (owner : Owner p key first.mem original)
    (hist : Lexical.History p mode key first (es ++ [.update (.retire loc)])
      ⟨.exec (effects e) :: .leave :: k, vs, m⟩)
    (ctx : Context p g m key) (head : m.scopes = s :: ss)
    (single : s.owned = [key.addr.block]) (due : s.exits = [(key.dtor, .loc key.addr)]) :
    let fault := State.final (.fault (.ub s!"{loc}: destruction outside its lifetime"))
    ∃ out, Lexical.History p mode key first (es ++ [.update (.retire loc)])
        ⟨.destroy key.dtor (.loc key.addr) :: .expire :: k, vs, out⟩ ∧
      Reaches p mode first.state fault ∧
      ∀ t, Step p mode (.live (.destroy key.dtor (.loc key.addr) :: .expire :: k) vs out) t ↔ t = fault := by
  obtain ⟨out, now, hold, updated⟩ := effects_retained owner hist ctx
  have owed : now.owedAt = some loc := by simp [hold.current.owed, Lexical.Event.retired]
  have index : key.addr.index = 0 := by
    obtain ⟨_, checked⟩ := owner.checked
    generalize key.id = id, key.name = name at checked
    cases checked; assumption
  have addr : (⟨key.addr.block, 0⟩ : Addr) = key.addr := by rw [← index]
  have same : (Value.loc key.addr == Value.loc key.addr) = true := by
    change (key.addr.block == key.addr.block && key.addr.index == key.addr.index) = true
    simp
  have schedule : cleanupCode out = [.destroy key.dtor (.loc key.addr), .expire] := by
    simp [cleanupCode, actions, hold.scopes, head, single, due, hold.root,
      owed, interleaveExits, addr, same]
  have dueNow : Lexical.History p mode key first (es ++ [.update (.retire loc)])
      ⟨.destroy key.dtor (.loc key.addr) :: .expire :: k, vs, out⟩ := by
    refine updated.other ?_ .idle
    simpa only [Point.state, schedule, List.cons_append, List.nil_append] using
      (Step.leave (p := p) (mode := mode) (m := out) (vs := vs) (k := k))
  exact ⟨out, dueNow, dueNow.gap owner rfl⟩

private theorem keep_tree (slot : NestedSlot p m key.id key.name key children)
    (earlier : g.block < key.addr.block) (frame : Frame g m out) :
    ∀ j ∈ key.addr.block :: children, out.blocks[j]? = m.blocks[j]? := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | desc
  · obtain ⟨_, here⟩ := slot.root
    exact (frame.keep _ (Nat.ne_of_gt earlier) _ here).trans here.symm
  obtain ⟨_, _, _, _, _, present, _, _⟩ := slot.parent desc
  cases slot with
  | owned _ shape =>
    exact (frame.keep _ (Nat.ne_of_gt (Nat.lt_trans earlier (shape.later desc))) _ present).trans
      present.symm

/-- Even inside the helper call and exception handler the owned blocks
are identical to their entry values. This also covers later generations
and allows the original name to be hidden by an intervening scope. -/
theorem Preserves.tree_cut {t : State} (h : Preserves p g key original es e k vs m out now)
    (slot : NestedSlot p m key.id key.name key children) (earlier : g.block < key.addr.block)
    (pre : Reaches p mode (.live (.exec (effects e) :: k) vs m) t) :
    (∃ code stack during, t = .live code stack during ∧
      during.memberActions (.loc key.addr) = m.memberActions (.loc key.addr) ∧
      ∀ j ∈ key.addr.block :: children, during.blocks[j]? = m.blocks[j]?) ∨
    Reaches p mode (.live k vs out) t := by
  apply (h.cut pre).imp_left
  rintro ⟨⟨_, _, _, rfl, frame, _⟩, _⟩
  have kept := keep_tree slot earlier frame
  exact ⟨_, _, _, rfl, slot.exits kept, kept⟩

/-- A body touching the shared integer cannot modify any owned descendant
or the order of a nested owner's member actions. The same argument applies
while the hierarchy is waiting to be reconstructed. -/
theorem Preserves.tree (h : Preserves p g key original es e k vs m out now)
    (slot : NestedSlot p m key.id key.name key children) (earlier : g.block < key.addr.block) :
    NestedSlot p out key.id key.name key children ∧
      out.memberActions (.loc key.addr) = m.memberActions (.loc key.addr) ∧
      ∀ j ∈ key.addr.block :: children, out.blocks[j]? = m.blocks[j]? := by
  have kept := keep_tree slot earlier h.frame
  exact ⟨slot.congr h.scopes kept, slot.exits kept, kept⟩

/-- The retry is a real placement instruction. It starts a fresh generation
for the root and every owned descendant, clears stale destructor markers and
retains the original registration. This stops before argument evaluation. -/
theorem effects_retry {arg : Expr}
    (owner : Owner p key first.mem original)
    (hist : Lexical.History p mode key first (es ++ [.update (.retire loc)])
      ⟨.exec (effects e) :: .exec (.eval (.placeClass i key.id key.name arg)) :: k, vs, m⟩)
    (ctx : Context p g m key) (slot : NestedSlot p m key.id key.name key children) :
    ∃ out again now next,
      Lexical.History p mode key first (es ++ [.update (.retire loc), .update .reserve])
        ⟨.eval arg :: .commitClass i key :: .drop :: k, vs, again⟩ ∧
      Reaches p mode first.state (.live (.eval (.placeClass i key.id key.name arg) :: .drop :: k) vs out) ∧
      out.blocks[key.addr.block]? = some (some now) ∧ now.phase = .ended ∧ now.owedAt = some loc ∧
      Step p mode (.live (.eval (.placeClass i key.id key.name arg) :: .drop :: k) vs out)
        (.live (.eval arg :: .commitClass i key :: .drop :: k) vs again) ∧
      NestedSlot p again key.id key.name key children ∧
      again.scopes = m.scopes ∧ again.blocks[key.addr.block]? = some (some next) ∧
      next.phase = .reserved ∧ next.owedAt = none ∧
      next.generation = original.generation + es.countP Lexical.Event.reservation + 1 ∧
      again.memberActions (.loc key.addr) = [] ∧
      ∀ j ∈ children, ∃ old fresh, m.blocks[j]? = some (some old) ∧
        again.blocks[j]? = some (some fresh) ∧ fresh.phase = .reserved ∧
        fresh.generation = old.generation + 1 ∧ fresh.destructor = none := by
  obtain ⟨out, now, hold, updated⟩ := effects_retained owner hist ctx
  obtain ⟨still, _, kept⟩ := hold.tree slot ctx.earlier
  have ended : now.phase = .ended := by simp [hold.current.phase, Lexical.Event.phase]
  have owed : now.owedAt = some loc := by simp [hold.current.owed, Lexical.Event.retired]
  let again := out.editTree key children now .reserve
  have image : TreeImage out again key children now .reserve := (treeImage_iff hold.root).mpr rfl
  have change : TreeTransition out key children .reserve (.ok again) :=
    .change hold.root (by rw [ended]; exact .retry) (by intro impossible; contradiction) image
  have edge : Lexical.Edge p key
      ⟨.eval (.placeClass i key.id key.name arg) :: .drop :: k, vs, out⟩ (.update .reserve)
      ⟨.eval arg :: .commitClass i key :: .drop :: k, vs, again⟩ :=
    .reserve rfl (.nested still change)
  have discarded : Lexical.History p mode key first (es ++ [.update (.retire loc)])
      ⟨.eval (.placeClass i key.id key.name arg) :: .drop :: k, vs, out⟩ :=
    updated.other .discard .idle
  refine ⟨out, again, now, _, by simpa using discarded.event edge,
    discarded.reaches, hold.root, ended, owed, edge.step,
    change.slot still, image.scopes.trans hold.scopes, image.root, rfl, rfl, ?_, ?_, ?_⟩
  · simp [classRoot, hold.current.generation, Lexical.Event.reservation]
  · cases still with
    | @owned b r _ base shape =>
      generalize key.id = id, key.name = name at base
      have present : out.blocks[key.addr.block]? = some (some b) := by cases base; assumption
      rw [hold.root] at present
      cases present
      exact change.no_actions hold.root (by cases base; assumption) shape (.inl rfl)
  · intro j mem
    obtain ⟨_, _, old, _, _, before, _⟩ := slot.parent mem
    have different : j ≠ key.addr.block := by
      cases slot with
      | owned _ shape => exact Nat.ne_of_gt (shape.later mem)
    refine ⟨old, treeField .reserve now j old, before, ?_, rfl, rfl, rfl⟩
    rw [image.child j different mem, kept _ (.tail _ mem), before]
    rfl

end Theseus.Lifetime.Replacement
