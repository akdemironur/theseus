import Theseus.MemberRollback
import Theseus.RollbackTrace

/-! The direct class members of a failed non-delegating constructor.
    Constructors run in declaration order [class.base.init]/13. We start
    after the owner's storage and member slots have been reserved. A
    successful `initField` step transfers an already completed child to
    that owner. The subsequent rollback order is derived, not prescribed
    by the construction history [except.ctor]/3. -/

namespace Theseus.RollbackTrace

/-- A still unstarted class member. A failed *child* with an unfinished tree of
    its own is outside this fragment. The owner may fail before, between
    or after the successful initializations. -/
def Reserved (m : Memory) (f : Member) : Prop :=
  ∃ a b name, f.isRef = false ∧ f.binding = some a ∧
    m.blocks[a.block]? = some (some b) ∧ b.storage = .member ∧
    b.ty = some (.record name) ∧ b.phase = .reserved ∧ b.destructor = none

/-- Reference members are allowed to share a referent. They contribute
    no additional owned children to this particular cleanup episode. -/
def LeafBlock (b : Block) : Prop :=
  b.storage = .member ∧ b.owedAt = none ∧ b.elements = none ∧ b.derivedRoot = none ∧
    ∀ f ∈ b.fields, f.isRef = true

def LeafAt (m : Memory) (t : Ticket) : Prop :=
  t.addr.index = 0 ∧ ∃ b, m.blocks[t.addr.block]? = some (some b) ∧ LeafBlock b

/-- The selected destructor name and generation are read at the transfer.
    The proof below rules out the fallback values on successful adoption. -/
def ticketAt (m : Memory) (x : Addr) : Ticket :=
  let b := m.blocks[x.block]?.join
  ⟨x, (b.map Block.generation).getD 0, (b.bind Block.destructor).getD ""⟩

/-- Inspect just the current instruction. A reference binding cannot
    transfer ownership. Account for every other field initialization
    explicitly, and exclude automatic destruction during this prefix. -/
def ordinaryConstruction : Code → Bool
  | [] | .destroy .. :: _ => false
  | .initField _ _ field :: _ => field.isRef
  | _ :: _ => true

theorem ordinaryConstruction_silent {code next : Code} {vs ws : Stack} {m out : Memory}
    (ordinary : ordinaryConstruction code = true) :
    observe (.live code vs m) (.live next ws out) = [] := by
  cases code with
  | nil => contradiction
  | cons cmd rest =>
    cases cmd <;> first | rfl | contradiction | skip
    rename_i i dest field
    change field.isRef = true at ordinary
    cases vs with
    | nil => rfl
    | cons v _ => cases v <;> simp [observe, ordinary]

/-- A construction prefix in the real machine. Each ordinary step is
    silent for this projection and frames the owner and already adopted
    member slots. It can change the active child's storage, local scopes,
    or borrowed scalar state. The adoption rule needs no frame premise.
    The leaf, layout and named-destructor conditions delimit the fragment. -/
inductive Building (p : Program) (mode : Policy) (parent : Addr) (owner : Block)
    (start : State) : List Member → List Ticket → Code → Stack → Memory → Prop where
  | beginOwner :
      start = .live code vs m →
      m.blocks[parent.block]? = some (some owner) →
      owner.phase = .constructing → owner.elements = none →
      (∀ f ∈ owner.fields, Reserved m f) →
      Building p mode parent owner start owner.fields [] code vs m
  | quiet :
      Building p mode parent owner start later done code vs m →
      Step p mode (.live code vs m) (.live next ws out) →
      ordinaryConstruction code = true →
      out.blocks[parent.block]? = m.blocks[parent.block]? →
      (∀ t ∈ done, out.blocks[t.addr.block]? = m.blocks[t.addr.block]?) →
      Building p mode parent owner start later done next ws out
  | adopt :
      Building p mode parent owner start (f :: later) done
        (.initField i dest field :: k) (.loc x :: vs) m →
      field.ty = .record name → field.isRef = false →
      owner.fields.find? (·.id == field.id) = some f →
      parent.block < x.block → x.index = 0 →
      m.blocks[x.block]? = some (some b) → LeafBlock b →
      fieldOwner m dest = .ok (.loc parent) →
      m.initField (.loc parent) field (.loc x) = .ok out →
      (ticketAt out x).dtor.isEmpty = false →
      Building p mode parent owner start later (done ++ [ticketAt out x]) k vs out

variable {p : Program} {mode : Policy} {parent x : Addr} {owner b : Block}
  {start : State} {later : List Member} {done : List Ticket} {code k : Code}
  {vs : Stack} {m out : Memory} {field : Param} {name : String}

/-- Field adoption stores only the transferred destructor at this block.
    Detaching the old lexical obligation may also change the scope stack. -/
theorem adoption_frame (ty : field.ty = .record name) (ref : field.isRef = false)
    (init : m.initField (.loc parent) field (.loc x) = .ok out)
    {j : Nat} (other : j ≠ x.block) : out.blocks[j]? = m.blocks[j]? := by
  simp [Memory.initField, ty, ref] at init
  conv at init => lhs; whnf
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at init
  repeat' first | contradiction | split at init
  all_goals cases init; simp [Ne.symm other]

/-- Pair each consumed declaration with the obligation actually transferred
    by its initializer. No cleanup order is built into this relation. -/
inductive Attached (m : Memory) (fields : List Member) : List Member → List Ticket → Prop where
  | nil : Attached m fields fields []
  | next : Attached m fields (f :: remain) prev → PendingMember m f t.dtor t.addr →
      Attached m fields remain (prev ++ [t])

theorem Attached.frame {fields : List Member} (h : Attached m fields later done)
    (same : ∀ t ∈ done, out.blocks[t.addr.block]? = m.blocks[t.addr.block]?) :
    Attached out fields later done := by
  induction h with
  | nil => exact .nil
  | next _ pending ih =>
    exact .next (ih fun t ht => same t (List.mem_append_left _ ht))
      (pending.preserve (same _ (by simp)))

theorem Attached.cleanup {fields : List Member} (h : Attached m fields later done)
    (suffix : MemberCleanup m later (done.reverse.map Ticket.instr ++ k) code) :
    MemberCleanup m fields k code := by
  induction h with
  | nil => exact suffix
  | next _ pending ih =>
    exact ih (.push pending (by simpa [Ticket.instr] using suffix))

/-- The ownership facts still available after the whole construction
    prefix. Distinctness is a consequence of consuming a fresh registration,
    not a restriction on the list of observed tickets. -/
structure Snapshot (parent : Addr) (owner : Block) (later : List Member)
    (done : List Ticket) (m : Memory) : Prop where
  root : m.blocks[parent.block]? = some (some owner)
  phase : owner.phase = .constructing
  single : owner.elements = none
  attached : Attached m owner.fields later done
  ready : Ready m done
  leaves : ∀ t ∈ done, LeafAt m t
  unique : (done.reverse.map (fun t => t.addr.block)).Nodup

theorem Snapshot.frame (h : Snapshot parent owner later done m)
    (root : out.blocks[parent.block]? = m.blocks[parent.block]?)
    (same : ∀ t ∈ done, out.blocks[t.addr.block]? = m.blocks[t.addr.block]?) :
    Snapshot parent owner later done out := by
  refine ⟨root.trans h.root, h.phase, h.single, h.attached.frame same, ?_, ?_, h.unique⟩
  · intro t mem
    unfold Ticket.Eligible
    rw [same t mem]
    exact h.ready t mem
  · intro t mem
    unfold LeafAt
    rw [same t mem]
    exact h.leaves t mem

private theorem fresh_block (ready : Ready m done) (present : m.blocks[x.block]? = some (some b))
    (fresh : b.destructor = none) : ∀ t ∈ done, t.addr.block ≠ x.block := by
  intro t mem eq
  obtain ⟨c, slot, _, _, _, due, _⟩ := ready t mem
  rw [eq, present] at slot
  cases slot
  rw [fresh] at due
  contradiction

/-- From a witnessed history of local machine steps, recover both the
    observation trace and the simultaneous ownership invariant. -/
theorem Building.invariant
    (h : Building p mode parent owner start later done code vs m) :
    Walk p mode start (done.map Event.adopted) (.live code vs m) ∧
      Snapshot parent owner later done m := by
  induction h with
  | beginOwner eq root phase single _ =>
    subst start
    exact ⟨.refl, root, phase, single, .nil, by simp [Ready], by simp, by simp⟩
  | quiet _ step ordinary root same ih =>
    refine ⟨?_, ih.2.frame root same⟩
    simpa only [ordinaryConstruction_silent ordinary, List.append_nil] using ih.1.trans (.single step)
  | @adopt f later done i dest field k x vs m name b out _ ty ref selected lt ix
      present leaf site init named ih =>
    obtain ⟨walk, hist⟩ := ih
    obtain ⟨old, slot, c, d, root, found, _, child, live, fresh, changed, pending⟩ :=
      adopted_pending ty ref (Nat.ne_of_lt lt) init
    obtain rfl : old = owner := by simpa [hist.root] using root.symm
    obtain rfl : slot = f := by simpa [selected] using found.symm
    have cb : c = b := by simpa [present] using child.symm
    subst c
    have distinct := fresh_block hist.ready present fresh
    have before := hist.frame (adoption_frame ty ref init (Nat.ne_of_lt lt))
      (fun t ht => adoption_frame ty ref init (distinct t ht))
    have observed : ticketAt out x = ⟨x, b.generation, d⟩ := by simp [ticketAt, changed]
    rw [observed] at named ⊢
    constructor
    · have transition : Step p mode (.live (.initField i dest field :: k) (.loc x :: vs) m)
          (.live k vs out) := by
        have step : Step p mode (.live (.initField i dest field :: k) (.loc x :: vs) m)
            (initializeField i dest field k (.loc x :: vs) m) := .initField
        simpa [initializeField, pop, Bind.bind, Except.bind, Pure.pure, Except.pure,
          site, init, checked] using step
      simpa [observe, ref, ty, changed] using walk.trans (.single transition)
    · refine ⟨before.root, before.phase, before.single, .next before.attached pending, ?_, ?_, ?_⟩
      · intro t mem
        rcases List.mem_append.mp mem with prev | last
        · exact before.ready t prev
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨_, changed, leaf.1, live, rfl, rfl, named,
            Nat.ne_of_gt (Nat.zero_lt_of_lt lt)⟩
      · intro t mem
        rcases List.mem_append.mp mem with prev | last
        · exact before.leaves t prev
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨ix, _, changed, leaf⟩
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
          List.nodup_cons]
        refine ⟨?_, before.unique⟩
        intro hit
        obtain ⟨t, mem, eq⟩ := List.mem_map.mp hit
        exact distinct t (List.mem_reverse.mp mem) eq

private theorem Reserved.absent {f : Member} (waiting : Reserved m f) :
    ∀ d a, ¬PendingMember m f d a := by
  obtain ⟨x, b, _, _, bind, present, _, _, phase, unowned⟩ := waiting
  intro d a pending
  cases pending with
  | registered _ same block due =>
    rw [bind] at same
    cases same
    rw [present] at block
    cases block
    rw [unowned] at due
    contradiction
  | ordinary _ same block _ started _ =>
    rw [bind] at same
    cases same
    rw [present] at block
    cases block
    exact started phase

private theorem reserved_cleanup (waiting : ∀ f ∈ later, Reserved m f) (k : Code) :
    MemberCleanup m later k k := by
  induction later with
  | nil => exact .nil
  | cons f rest ih =>
    exact .skip (waiting f (.head _)).absent
      (ih fun g mem => waiting g (List.mem_cons_of_mem _ mem))

/-- The call frame can leave a discarded result in front of the
    pending registration. The registration itself must still be present. -/
inductive FailureGuard (parent : Addr) : Code → Code → Prop where
  | register {outer : String} {k : Code} :
      FailureGuard parent (.register outer (.loc parent) :: k) k
  | drop {guard k : Code} :
      FailureGuard parent guard k → FailureGuard parent (.drop :: guard) k

theorem FailureGuard.scan {guard : Code} (g : FailureGuard parent guard k) (ex : ExceptionObject) :
    nextUnwind ex guard = .cleanup [.destroyMembers (.loc parent)] k := by
  induction g with
  | register => rfl
  | drop _ ih => exact ih

/-- The remaining declarations contribute no action. The transfer history
    forces the entire reverse order, including the empty prefix case. -/
theorem Snapshot.plan (h : Snapshot parent owner later done m)
    (waiting : ∀ f ∈ later, Reserved m f) (tail : Code) :
    ((m.memberActions (.loc parent)).map (fun (d, sub) => Instr.destroy d sub) ++ tail) =
      done.reverse.map Ticket.instr ++ tail := by
  have plan := h.attached.cleanup (k := tail) (reserved_cleanup waiting _)
  simpa only [Memory.memberActions, h.root, h.single] using memberCleanup_iff.mp plan

variable {guard : Code} {ex : ExceptionObject}

/-- Exactly two transitions leave the failed owner's registration guard.
    Neither enters its destructor or that of any member. -/
theorem Snapshot.descent (h : Snapshot parent owner later done m)
    (waiting : ∀ f ∈ later, Reserved m f) (g : FailureGuard parent guard k)
    (p : Program) (mode : Policy) (ex : ExceptionObject) (vs : Stack) :
    let fromGuard := State.live (.propagate ex :: guard) vs m
    let scheduled := State.live (done.reverse.map Ticket.instr ++
      .endObject (.loc parent) :: .propagate ex :: k) vs m
    Steps p mode 2 fromGuard scheduled ∧ Walk p mode fromGuard [] scheduled := by
  dsimp only
  rw [← h.plan waiting]
  have first : Step p mode (.live (.propagate ex :: guard) vs m)
      (.live (.destroyMembers (.loc parent) :: .propagate ex :: k) vs m) :=
    .unwindCleanup (code := [.destroyMembers (.loc parent)]) (rest := k) (g.scan ex)
  exact ⟨.cons first (.cons .destroyMembers .refl), .cons first (.cons .destroyMembers .refl)⟩

/-- Invert both propagation and member expansion. Even with unrestricted
choices there is exactly one checkpoint at which an episode can begin. -/
theorem Snapshot.descent_iff (h : Snapshot parent owner later done m)
    (waiting : ∀ f ∈ later, Reserved m f) (g : FailureGuard parent guard k)
    {p : Program} {mode : Policy} {vs : Stack} {target : State} :
    Steps p mode 2 (.live (.propagate ex :: guard) vs m) target ↔
      target = .live (done.reverse.map Ticket.instr ++
        .endObject (.loc parent) :: .propagate ex :: k) vs m := by
  constructor
  · intro path
    cases path with
    | cons first rest =>
      cases first with
      | unwindCleanup scan =>
        rw [g.scan ex] at scan
        cases scan
        cases rest with
        | cons second stop =>
          cases second
          cases stop
          rw [← h.plan waiting]
          rfl
      | catchException scan | terminate scan => rw [g.scan ex] at scan; contradiction
  · rintro rfl
    exact (h.descent waiting g p mode ex vs).1

theorem Building.leaves (h : Building p mode parent owner start later done code vs m) :
    ∀ t ∈ done.reverse, LeafAt m t :=
  fun t mem => h.invariant.2.leaves t (List.mem_reverse.mp mem)

/-- The construction walk reaches the exact pending work list with its
    original lifetime generations intact. The subsequent execution of user
    destructors requires a separate argument about their machine steps. -/
theorem Building.rollback
    (h : Building p mode parent owner start later done (.propagate ex :: guard) vs m)
    (g : FailureGuard parent guard k) (waiting : ∀ f ∈ later, Reserved m f) :
    Walk p mode start (done.map Event.adopted)
      (.live (done.reverse.map Ticket.instr ++ .endObject (.loc parent) ::
         .propagate ex :: k) vs m) ∧
    Ready m done.reverse ∧ (done.reverse.map (fun t => t.addr.block)).Nodup := by
  obtain ⟨walk, snapshot⟩ := h.invariant
  have descent := (snapshot.descent waiting g p mode ex vs).2
  refine ⟨?_, fun t mem => snapshot.ready t (List.mem_reverse.mp mem), snapshot.unique⟩
  simpa only [List.append_nil] using walk.trans descent

end Theseus.RollbackTrace
