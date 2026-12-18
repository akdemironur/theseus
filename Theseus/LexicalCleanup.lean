import Theseus.ClassAlias
import Theseus.TreeSteps
import Theseus.Run

namespace Theseus.Lexical
open Memory

/-! [basic.life]/8–9. A lexical destructor belongs to a declaration.
A new complete object of the same type may take over that responsibility
after transparent replacement. A failed attempt cannot do so.

We track one mutable complete automatic object with a non-trivial
destructor. The source restrictions (no const object, different-type
overlay or potentially overlapping subobject) remain frontend obligations.
The machine checks the original declaration, type and destructor at
placement. Only the root is protected here. Scalar payloads, descendants
and unrelated objects may change between lifetime transitions. -/

structure Point where
  code : Code
  stack : Stack
  mem : Memory

def Point.state (s : Point) := State.live s.code s.stack s.mem

/-- Allow stack changes, fresh allocation and mutation or retirement of
other blocks. The footprint is per machine step, never an assumption that
two whole evaluations commute. A root reference-field rebind, for example,
is not covered by this frame. -/
inductive Away (root : Nat) : Memory → Memory → Prop where
  | idle : Away root m m
  | push : Away root m {m with scopes := s :: m.scopes}
  | pop : m.scopes = s :: ss → root ∉ s.owned → Away root m {m with scopes := ss}
  | append : Away root m {m with blocks := m.blocks ++ fresh}
  | set : j ≠ root → Away root m {m with blocks := m.blocks.setIfInBounds j block}
  | localEdit : ¬ footprint root → LocalEdit footprint m edit → edit m = .ok out → Away root m out
  | trans : Away root m mid → Away root mid out → Away root m out

theorem Away.refl (m : Memory) : Away root m m := .idle

theorem Away.present {m out : Memory} (h : Away root m out)
    (atRoot : m.blocks[root]? = some (some b)) : out.blocks[root]? = some (some b) := by
  induction h with
  | idle | push | pop => exact atRoot
  | append =>
    have lt := (Array.getElem?_eq_some_iff.mp atRoot).choose
    simpa [Array.getElem?_append, lt] using atRoot
  | set ne => exact (Array.getElem?_setIfInBounds_ne ne).trans atRoot
  | localEdit outside localize ok => exact ((localize.frame ok).keep _ outside).trans atRoot
  | trans _ _ ih ij => exact ij (ih atRoot)

/-- Scopes above the protected owner may change. Its entire exit order
and the scopes below it survive each admissible edit. -/
def Retained (s : Scope) (outer : List Scope) (m : Memory) : Prop :=
  ∃ inner, m.scopes = inner ++ s :: outer

theorem Away.retained (h : Away root m out) (owned : root ∈ s.owned)
    (before : Retained s outer m) : Retained s outer out := by
  induction h with
  | idle | append | set => exact before
  | push =>
    rename_i _ top
    obtain ⟨inner, eq⟩ := before
    exact ⟨top :: inner, by simp [eq]⟩
  | pop eq safe =>
    obtain ⟨inner, start⟩ := before
    rw [eq] at start
    cases inner with
    | nil => cases start; contradiction
    | cons _ rest => exact ⟨rest, (List.cons.inj start).2⟩
  | localEdit _ edit ok =>
    unfold Retained at *
    rwa [(edit.frame ok).scopes]
  | trans _ _ ih ij => exact ij (ih before)

/-- The two checked storage implementations share the same root effects. -/
inductive Update (p : Program) (key : ClassKey) (m : Memory) (op : ClassAction)
    (out : Memory) : Prop where
  | flat : ClassSlot p m key.id key.name key → ClassTransition m key op (.ok out) →
      Update p key m op out
  | nested : NestedSlot p m key.id key.name key ids → TreeTransition m key ids op (.ok out) →
      Update p key m op out

theorem Update.realize (h : Update p key m op out) (next : Memory → State) :
    ClassUpdate p i m key op next (next out) := by
  cases h with
  | flat slot change => exact .changed slot change
  | nested slot change => exact .tree (slot.not_flat key) (.changed slot change)

theorem Update.image {m out : Memory} {key : ClassKey} (h : Update p key m op out)
    (atRoot : m.blocks[key.addr.block]? = some (some b)) :
    AllowedClassAction b.phase op ∧
      out.blocks[key.addr.block]? = some (some (classRoot key b op)) := by
  cases h with
  | flat _ change =>
    refine ⟨?_, (change.image atRoot).root⟩
    cases change with
    | change old permit => rw [atRoot] at old; cases old; exact permit
  | nested _ change =>
    refine ⟨?_, (change.image atRoot).root⟩
    cases change with
    | change old permit => rw [atRoot] at old; cases old; exact permit

theorem Update.scopes (h : Update p key m op out) : out.scopes = m.scopes := by
  cases h with
  | flat _ change | nested _ change => exact change.frame.2.1

inductive Event where
  | update (op : ClassAction)
  | destroy
  deriving DecidableEq

/-- Every observed event is a real instruction. Constructor/destructor
entry may allocate new parameter blocks as part of the same step. -/
inductive Edge (p : Program) (key : ClassKey) : Point → Event → Point → Prop where
  | reserve : m.lookup key.id = m.lookup alias → Update p key m .reserve out →
      Edge p key ⟨.eval (.placeClass i alias key.name e) :: k, vs, m⟩ (.update .reserve)
        ⟨.eval e :: .commitClass i key :: k, vs, out⟩
  | start : replacementSite k = some key →
      Update p key m (.start false) mid →
      rebuildBody p i f order k vs key mid = target.state → Away key.addr.block mid target.mem →
      Edge p key ⟨.construct i f order :: k, vs, m⟩ (.update (.start false)) target
  | zero : replacementSite k = some key →
      Update p key m (.start true) mid →
      rebuildBody p i f [] k vs key mid = target.state → Away key.addr.block mid target.mem →
      Edge p key ⟨.valueConstruct i f :: k, vs, m⟩ (.update (.start true)) target
  | commit : Update p key m .publish out →
      Edge p key ⟨.commitClass i key :: k, vs, m⟩ (.update .publish)
        ⟨k, .ptr key.addr :: vs, out⟩
  | explicit : (ClassTarget p m alias key.name key ∨ NestedTarget p m alias key.name key) →
      m.beginDestruction (.loc key.addr) = .ok during →
      explicitBody p i key k vs during = target.state → Away key.addr.block during target.mem →
      Edge p key ⟨.eval (.endClass i alias key.name) :: k, vs, m⟩ .destroy target
  | retire : ClassSlot p m key.id key.name key → ClassTransition m key (.retire i.atLoc) (.ok out) →
      Edge p key ⟨.retireClass i key :: k, vs, m⟩ (.update (.retire i.atLoc)) ⟨k, vs, out⟩
  | finish : Update p key m (.retire i.atLoc) out →
      Edge p key ⟨.finishClass i key :: k, vs, m⟩ (.update (.retire i.atLoc)) ⟨k, vs, out⟩

private theorem original_target {key : ClassKey} (slot : NestedSlot p m key.id key.name key ids) :
    NestedTarget p m key.id key.name key := by
  have original := slot
  generalize key.id = x, key.name = name at slot
  cases slot with
  | owned owner _ =>
    cases owner with
    | localSlot hx hb _ _ _ _ _ declaration =>
      exact .bound (.named hx hb declaration hx) original

theorem Edge.step {x y : Point} (h : Edge p key x e y) : Step p mode x.state y.state := by
  cases h with
  | reserve same edit =>
    apply (Step.placeClass_alias_iff same).mp
    cases edit with
    | flat slot change => exact .placeClass (.found slot.target (.changed slot change))
    | nested slot change =>
      exact .placeClass (.nested (original_target slot)
        (.tree (slot.not_flat key) (.changed slot change)))
  | start site edit result _ =>
    rw [← result]
    exact .beginCtor (.replace site (edit.realize _))
  | zero site edit result _ =>
    rw [← result]
    exact .valueConstruct (.replace site (edit.realize _))
  | commit edit => exact .commitClass (edit.realize _)
  | explicit selected begin result _ =>
    rw [← result]
    rcases selected with flat | nested
    · exact .endClass (.found flat (.call begin))
    · exact .endClass (.nested nested (.call begin))
  | retire slot change => exact .retireClass (.flat slot (.changed slot change))
  | finish edit => exact .finishClass (edit.realize _)

def Event.change (key : ClassKey) (b : Block) : Event → Block
  | .update op => classRoot key b op
  | .destroy => {b with phase := .destroying}

def Event.allowed (b : Block) : Event → Prop
  | .update op => AllowedClassAction b.phase op
  | .destroy => b.phase = .live

theorem Edge.image {x y : Point} {key : ClassKey} (h : Edge p key x e y)
    (atRoot : x.mem.blocks[key.addr.block]? = some (some b)) :
    e.allowed b ∧ y.mem.blocks[key.addr.block]? = some (some (e.change key b)) := by
  cases h with
  | reserve _ edit | commit edit | finish edit => exact edit.image atRoot
  | start _ edit _ frame | zero _ edit _ frame =>
    obtain ⟨allowed, location⟩ := edit.image atRoot
    exact ⟨allowed, frame.present location⟩
  | explicit _ begin _ frame =>
    obtain ⟨live, _, _, during, _⟩ := beginDestruction_spec atRoot begin
    exact ⟨live, frame.present during⟩
  | retire slot change => exact (Update.flat slot change).image atRoot

theorem Edge.retained {x y : Point} {key : ClassKey} (h : Edge p key x e y)
    (root : x.mem.blocks[key.addr.block]? = some (some b)) (owned : key.addr.block ∈ s.owned)
    (before : Retained s outer x.mem) : Retained s outer y.mem := by
  obtain ⟨inner, eq⟩ := before
  cases h with
  | reserve _ edit | commit edit | finish edit => exact ⟨inner, edit.scopes.trans eq⟩
  | start _ edit _ frame | zero _ edit _ frame =>
    exact frame.retained owned ⟨inner, edit.scopes.trans eq⟩
  | explicit _ begin _ frame =>
    exact frame.retained owned ⟨inner, (beginDestruction_spec root begin).2.2.1.trans eq⟩
  | retire _ change => exact ⟨inner, change.frame.2.1.trans eq⟩

/-- The event list records only lifetime instructions on this root.
Intervening steps are present in the derivation, including the interior
of any user-defined body. No branch assumes an endpoint generation. -/
inductive History (p : Program) (mode : Policy) (key : ClassKey) (initial : Point) :
    List Event → Point → Prop where
  | nil : History p mode key initial [] initial
  | other : History p mode key initial es x → Step p mode x.state y.state →
      Away key.addr.block x.mem y.mem → History p mode key initial es y
  | event : History p mode key initial es x → Edge p key x e y →
      History p mode key initial (es ++ [e]) y

variable {p : Program} {mode : Policy} {key : ClassKey} {first last : Point} {es : List Event}

theorem History.reaches (h : History p mode key first es last) :
    Reaches p mode first.state last.state := by
  induction h with
  | nil => exact .refl
  | other _ hs _ ih => exact ih.trans (.cons hs .refl)
  | event _ change ih => exact ih.trans (.cons change.step .refl)

def Event.phase : Event → Phase
  | .update .reserve => .reserved
  | .update (.start _) => .constructing
  | .update .publish => .live
  | .update (.retire _) => .ended
  | .destroy => .destroying

def Event.retired : Event → Option String
  | .update (.retire loc) => some loc
  | _ => none

def Event.reservation : Event → Bool
  | .update .reserve => true
  | _ => false

/-- No body-local computation can stand in for publication. The last
three lifetime events of a successful replacement must be in this order. -/
def Published (es : List Event) : Prop :=
  es = [] ∨ ∃ pre z, es = pre ++ [.update .reserve, .update (.start z), .update .publish]

def Origin (es : List Event) : Phase → Prop
  | .live => Published es
  | .reserved => ∃ pre, es = pre ++ [.update .reserve]
  | .constructing => ∃ pre z, es = pre ++ [.update .reserve, .update (.start z)]
  | _ => True

private theorem Origin.next (origin : Origin es b.phase) (ok : e.allowed b) :
    Origin (es ++ [e]) (e.change key b).phase := by
  cases e with
  | destroy => trivial
  | update op =>
    change AllowedClassAction b.phase op at ok
    generalize b.phase = phase at ok origin
    cases ok with
    | replace | retry => exact ⟨_, rfl⟩
    | @beginCtor z =>
      obtain ⟨pre, rfl⟩ := origin
      exact ⟨pre, z, by simp⟩
    | complete =>
      obtain ⟨pre, z, rfl⟩ := origin
      exact Or.inr ⟨pre, z, by simp⟩
    | argumentFailure | ctorFailure | destroyed => trivial

/-- The tracked declaration has one address, type and extent, but may
contain many successive lifetimes. Failed reservations also count. -/
structure Current (original : Block) (es : List Event) (now : Block) : Prop where
  storage : now.storage = original.storage
  declared : now.localDecl = original.localDecl
  ty : now.ty = original.ty
  extent : now.size = original.size
  bytes : now.recordBytes = original.recordBytes
  position : now.position = original.position
  generation : now.generation = original.generation + es.countP Event.reservation
  phase : now.phase = (es.getLast?.map Event.phase).getD .live
  owed : now.owedAt = es.getLast?.bind Event.retired
  origin : Origin es now.phase

private theorem Current.next (current : Current b es now) (ok : e.allowed now)
    (dtor : key.dtor.isEmpty = false) :
    Current b (es ++ [e]) (e.change key now) := by
  have origin := Origin.next (key := key) current.origin ok
  have due : now.phase ≠ .ended → now.owedAt = none := by
    rw [current.phase, current.owed]
    cases es.getLast? with
    | none => simp
    | some action => cases action with
      | destroy => simp [Event.retired]
      | update op => cases op <;> simp [Event.phase, Event.retired]
  cases e with
  | destroy =>
    have clean := due (by rw [show now.phase = .live from ok]; decide)
    exact ⟨current.storage, current.declared, current.ty, current.extent, current.bytes,
      current.position, by simp [Event.change, current.generation, Event.reservation],
      by simp [Event.change, Event.phase], by simp [Event.change, clean, Event.retired], origin⟩
  | update op =>
    change AllowedClassAction now.phase op at ok
    have clear : (op = .publish ∨ ∃ z, op = .start z) → now.owedAt = none := by
      intro happens
      apply due
      intro ended
      rw [ended] at ok
      cases ok
      simp at happens
    cases op <;>
      refine ⟨current.storage, current.declared, current.ty, current.extent, current.bytes,
        current.position, ?_, ?_, ?_, origin⟩ <;>
      simp [Event.change, classRoot, Event.phase, Event.retired, Event.reservation,
        current.generation, dtor, Nat.add_assoc] at clear ⊢
    all_goals assumption

theorem History.current (h : History p mode key first es last)
    (atRoot : first.mem.blocks[key.addr.block]? = some (some b))
    (live : b.phase = .live) (clear : b.owedAt = none) (dtor : key.dtor.isEmpty = false) :
    ∃ now, last.mem.blocks[key.addr.block]? = some (some now) ∧ Current b es now := by
  induction h with
  | nil => exact ⟨b, atRoot, rfl, rfl, rfl, rfl, rfl, rfl, by simp, live, clear, by rw [live]; exact Or.inl rfl⟩
  | other _ _ frame ih =>
    obtain ⟨_, root, current⟩ := ih
    exact ⟨_, frame.present root, current⟩
  | event _ step ih =>
    obtain ⟨_, root, current⟩ := ih
    obtain ⟨ok, reached⟩ := step.image root
    exact ⟨_, reached, current.next ok dtor⟩

/-- Initial evidence is supplied only once. In particular a body need
not preserve the declaration lookup while another scope is on top. -/
structure Owner (p : Program) (key : ClassKey) (m : Memory) (b : Block) : Prop where
  checked : ∃ r, ClassOwner p m key.id key.name key b r
  live : b.phase = .live
  clear : b.owedAt = none
  nontrivial : key.dtor.isEmpty = false

theorem Owner.present (owner : Owner p key m b) :
    m.blocks[key.addr.block]? = some (some b) := by
  obtain ⟨_, checked⟩ := owner.checked
  generalize key.id = id, key.name = name at checked
  cases checked; assumption

theorem History.retained (h : History p mode key first es last)
    (owner : Owner p key first.mem b) (owned : key.addr.block ∈ s.owned)
    (before : Retained s outer first.mem) : Retained s outer last.mem := by
  induction h with
  | nil => exact before
  | other _ _ frame ih => exact frame.retained owned ih
  | event prior edge ih =>
    obtain ⟨_, root, _⟩ :=
      prior.current owner.present owner.live owner.clear owner.nontrivial
    exact edge.retained root owned ih

/-- Re-entering the owning scope leaves the original destructor in the
cleanup stream, even in a gap. The stream can still be interrupted before
this particular command. -/
theorem History.scheduled (h : History p mode key first es last)
    (owner : Owner p key first.mem b) (owned : key.addr.block ∈ s.owned)
    (pending : (key.dtor, Value.loc key.addr) ∈ s.exits)
    (before : Retained s outer first.mem)
    (depth : last.mem.scopes.length = outer.length + 1) :
    Instr.destroy key.dtor (.loc key.addr) ∈ cleanupCode last.mem := by
  obtain ⟨inner, suffix⟩ := h.retained owner owned before
  simp [suffix] at depth
  subst inner
  obtain ⟨now, root, current⟩ :=
    h.current owner.present owner.live owner.clear owner.nontrivial
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(key.dtor, Value.loc key.addr), (active_exits suffix).subset ?_, rfl⟩
  refine List.mem_filter.mpr ⟨pending, ?_⟩
  simp only [root, Option.join_some, Option.any_some, current.phase, current.owed]
  cases es.getLast? with
  | none => rfl
  | some event => cases event with
    | destroy => rfl
    | update op => cases op <;> rfl

private theorem Owner.pending (owner : Owner p key m b) :
    ∃ s outer, Retained s outer m ∧ key.addr.block ∈ s.owned ∧
      (key.dtor, Value.loc key.addr) ∈ s.exits := by
  have scheduled : m.scheduled key.addr key.dtor = true := by
    obtain ⟨_, checked⟩ := owner.checked
    generalize key.id = id, key.name = name at checked
    cases checked; assumption
  obtain ⟨s, member, test⟩ := List.any_eq_true.mp scheduled
  obtain ⟨owns, exits⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨⟨fn, obj⟩, due, selected⟩ := List.any_eq_true.mp exits
  obtain ⟨dtor, addr⟩ := Bool.and_eq_true_iff.mp selected
  obtain ⟨inner, outer, suffix⟩ := List.mem_iff_append.mp member
  refine ⟨s, outer, ⟨inner, suffix⟩, List.contains_iff_mem.mp owns, ?_⟩
  have same : obj = Value.loc key.addr := by
    cases obj <;> try contradiction
    rename_i a
    change (a == key.addr) = true at addr
    generalize key.addr = x at *
    cases a; cases x
    change (_ == _ && _ == _) = true at addr
    simp at addr
    cases addr.left; cases addr.right; rfl
  rwa [eq_of_beq dtor, same] at due

/-- One declaration determines a fixed owning scope for every admitted
continuation. Returning to its depth exposes the original cleanup action. -/
theorem Owner.registration (owner : Owner p key first.mem b) :
    ∃ s outer, Retained s outer first.mem ∧ key.addr.block ∈ s.owned ∧
      (key.dtor, Value.loc key.addr) ∈ s.exits ∧
      ∀ {mode es last}, History p mode key first es last →
        Retained s outer last.mem ∧
        (last.mem.scopes.length = outer.length + 1 →
          Instr.destroy key.dtor (.loc key.addr) ∈ cleanupCode last.mem) := by
  obtain ⟨s, outer, before, owned, pending⟩ := owner.pending
  exact ⟨s, outer, before, owned, pending, fun h =>
    ⟨h.retained owner owned before, h.scheduled owner owned pending before⟩⟩

theorem Current.published (current : Current b es now) :
    now.phase = .live ↔ Published es := by
  constructor
  · intro live
    have origin := current.origin
    rw [live] at origin
    exact origin
  · rw [current.phase]
    rintro (rfl | ⟨pre, z, rfl⟩)
    · rfl
    · simp [Event.phase]

/-- Inversion of the actual automatic call. A live successor requires
successful entry into destruction, before the user body is evaluated. -/
private theorem dispatch {m : Memory} {vs ws : Stack} {k c : Code} {out : Memory}
    (dtor : key.dtor.isEmpty = false)
    (step : Step p mode (.live (.destroy key.dtor (.loc key.addr) :: k) vs m) (.live c ws out)) :
    ∃ during, m.beginDestruction (.loc key.addr) = .ok during := by
  cases step with
  | destroy action =>
    have eq := autoDestroy_iff.mp action
    unfold autoDestroy at eq
    split at eq <;> try contradiction
    unfold destroyObject at eq
    rw [ite_eq_right (by simp [dtor])] at eq
    cases begin : m.beginDestruction (.loc key.addr) with
    | ok during => exact ⟨during, rfl⟩
    | error f => simp [begin, Bind.bind, Except.bind] at eq

/-- A retained call can enter only the initial lifetime or the latest
successfully published replacement. Its storage and type agree exactly
with the declaration, but its object generation counts *all* reservations.
The state checked here is the actual beginDestruction store, before binding
the destructor's parameters. -/
theorem History.implicit_target (h : History p mode key first es last)
    (owner : Owner p key first.mem b)
    (command : last.code = .destroy key.dtor (.loc key.addr) :: k)
    (step : Step p mode last.state (.live c ws out)) :
    Published es ∧ ∃ now during,
      last.mem.blocks[key.addr.block]? = some (some now) ∧
      now.storage = .auto ∧ now.localDecl = some key.id ∧ now.ty = some (.record key.name) ∧
      now.position = none ∧ now.size = 1 ∧ now.recordBytes = b.recordBytes ∧
      now.generation = b.generation + es.countP Event.reservation ∧
      now.phase = .live ∧
      last.mem.beginDestruction (.loc key.addr) = .ok during ∧
      during.blocks[key.addr.block]? = some (some {now with phase := .destroying}) ∧
      during.beginDestruction (.loc key.addr) = .error (.ub "destructor already running") := by
  unfold Point.state at step
  rw [command] at step
  obtain ⟨during, begin⟩ := dispatch owner.nontrivial step
  obtain ⟨now, root, current⟩ :=
    h.current owner.present owner.live owner.clear owner.nontrivial
  obtain ⟨live, _, _, duringRoot, twice⟩ := beginDestruction_spec root begin
  refine ⟨current.published.mp live, now, during, root, ?_, ?_, ?_, ?_, ?_, current.bytes,
    current.generation, live, begin, duringRoot, twice⟩
  all_goals
    obtain ⟨_, checked⟩ := owner.checked
    generalize key.id = id, key.name = name at checked
    cases checked with
    | localSlot _ _ _ _ _ _ kind own ty len _ pos =>
      first | exact current.storage.trans kind | exact current.declared.trans own
            | exact current.ty.trans ty | exact current.position.trans pos
            | exact current.extent.trans len

/-- A failed construction or explicit destruction that has not been
followed by a retry reaches the existing [basic.life]/9 diagnostic.
It is the only step here, independently of the scheduling policy. -/
theorem History.gap (h : History p mode key first (es ++ [.update (.retire loc)]) last)
    (owner : Owner p key first.mem b)
    (command : last.code = .destroy key.dtor (.loc key.addr) :: k) :
    let fault := State.final (.fault (.ub s!"{loc}: destruction outside its lifetime"))
    Reaches p mode first.state fault ∧ ∀ t, Step p mode last.state t ↔ t = fault := by
  obtain ⟨now, root, current⟩ :=
    h.current owner.present owner.live owner.clear owner.nontrivial
  have owed : now.owedAt = some loc := by simp [current.owed, Event.retired]
  have missing : missingReplacement last.mem (.loc key.addr) = some loc := by
    simp [missingReplacement, root, owed]
  have fail : Step p mode last.state
      (.final (.fault (.ub s!"{loc}: destruction outside its lifetime"))) := by
    unfold Point.state
    rw [command]
    exact .destroy (.missing missing)
  refine ⟨h.reaches.trans (.cons fail .refl), fun t => ⟨?_, by rintro rfl; exact fail⟩⟩
  intro step
  unfold Point.state at step
  rw [command] at step
  cases step with
  | destroy action =>
    have eq := autoDestroy_iff.mp action
    simpa [autoDestroy, missing] using eq.symm

end Theseus.Lexical
