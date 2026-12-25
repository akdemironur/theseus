import Theseus.ClassStorage
import Theseus.TreeTransition
import Theseus.MemoryLaws

namespace Theseus.Memory

theorem TreeTransition.image {m out : Memory} {key : ClassKey}
    (h : TreeTransition m key ids op (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b)) :
    TreeImage m out key ids b op := by
  cases h with
  | change hb _ _ image => rw [root] at hb; cases hb; exact image

/-- The same declared owner and all of its aliases keep their coordinates.
    No separate registration is added for a replacement or its children. -/
theorem TreeTransition.frame {m out : Memory} {key : ClassKey}
    (h : TreeTransition m key ids op (.ok out)) :
    out.blocks.size = m.blocks.size ∧ out.scopes = m.scopes ∧
    (∀ id, out.lookup id = m.lookup id) ∧
    (∀ a d, out.scheduled a d = m.scheduled a d) ∧
    ∀ j, j ≠ key.addr.block → j ∉ ids → out.blocks[j]? = m.blocks[j]? := by
  cases h with
  | change hb _ _ image =>
    refine ⟨?_, image.scopes, fun id => by simp [lookup, image.scopes],
      fun a d => by simp [scheduled, image.scopes], image.other⟩
    rw [← (treeImage_iff hb).mp image]
    simp [editTree]

theorem TreeTransition.owner {m out : Memory} {id name : String}
    (h : TreeTransition m key ids op (.ok out)) (owner : ClassOwner p m id name key b r) :
    ClassOwner p out id name key (classRoot key b op) r := by
  cases owner with
  | localSlot hx hb hr rt nz ix kind own ty len elems pos arr pref due =>
    obtain ⟨_, scopes, lookup, scheduled, _⟩ := h.frame
    refine .localSlot ((lookup id).trans hx) (h.image hb).root hr ?_ nz ix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ((scheduled _ _).trans due)
    · simpa [inConstant, constantFloor, scopes] using rt
    all_goals cases op <;> assumption

/-- Reservation discards reference bindings but keeps the coordinate of
    every ordinary field, including an as-yet unconstructed class member. -/
def treeBinding (op : ClassAction) (f : Member) : Member :=
  match op with
  | .reserve => if f.isRef then {f with binding := none} else f
  | _ => f

structure TreeIdentity (op : ClassAction) (c d : Block) : Prop where
  generation : d.generation = (if op = .reserve then c.generation + 1 else c.generation)
  storage : d.storage = c.storage
  localDecl : d.localDecl = c.localDecl
  ty : d.ty = c.ty
  size : d.size = c.size
  position : d.position = c.position
  recordBytes : d.recordBytes = c.recordBytes
  variants : d.variants = c.variants
  derivedRoot : d.derivedRoot = c.derivedRoot
  fields : d.fields = c.fields.map (treeBinding op)

private theorem rootIdentity : TreeIdentity op b (classRoot key b op) := by
  cases op <;> constructor <;> first | rfl | exact (List.map_id _).symm

private theorem childIdentity : TreeIdentity op c (treeField op b j c) := by
  cases op <;> simp only [treeField]
  case start => split <;> constructor <;> first | rfl | exact (List.map_id _).symm
  all_goals constructor <;> first | rfl | exact (List.map_id _).symm

private theorem TreeImage.present {m out : Memory}
    (image : TreeImage m out key ids b op) (outside : key.addr.block ∉ ids)
    (mem : j ∈ ids) (hb : m.blocks[j]? = some (some c)) :
    out.blocks[j]? = some (some (treeField op b j c)) := by
  have ne : j ≠ key.addr.block := by rintro rfl; contradiction
  simp [image.child j ne mem, hb]

/-- [basic.life]/8. Each reservation advances every generation exactly
    once. The layout and the entire tree of ordinary bindings are stable. -/
theorem TreeTransition.generations {m out : Memory} {key : ClassKey}
    (h : TreeTransition m key ids op (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b))
    (shape : NestedFields m p key.addr b r ids) :
    (∃ d, out.blocks[key.addr.block]? = some (some d) ∧ TreeIdentity op b d) ∧
    ∀ j ∈ ids, ∃ c d, m.blocks[j]? = some (some c) ∧ out.blocks[j]? = some (some d) ∧
      TreeIdentity op c d := by
  have image := h.image root
  refine ⟨⟨_, image.root, rootIdentity⟩, ?_⟩
  intro j mem
  obtain ⟨_, _, _, _, _, edge⟩ := shape.descendant mem
  exact ⟨_, _, edge.present, image.present shape.not_mem mem edge.present, childIdentity⟩

private theorem ChildSlot.after {m out : Memory} {x : Addr}
    (edge : ChildSlot m a f t x c) (image : TreeImage m out key ids b op)
    (outside : key.addr.block ∉ ids) (mem : x.block ∈ ids) :
    ChildSlot out a f t x (treeField op b x.block c) := by
  obtain ⟨bind, hb, ix, gt, kind, pos, size, ty, name, pref, elems, arr, row, pending, whole,
    root, vars⟩ := edge
  refine ⟨bind, image.present outside mem hb, ix, gt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals cases op <;> try assumption
  all_goals simp only [treeField]; split <;> assumption

private theorem treeBinding_ordinary (op : ClassAction) (ref : f.isRef = false) :
    treeBinding op f = f := by cases op <;> simp [treeBinding, ref]

private theorem childDestructor :
    (treeField op b j c).destructor = none ∨
      (treeField op b j c).destructor = c.destructor := by
  cases op with
  | reserve | retire => exact .inl rfl
  | publish => exact .inr rfl
  | start => simp only [treeField]; split <;> exact .inr rfl

private theorem recordShape_after {m out : Memory}
    (image : TreeImage m out key ids b op) (outside : key.addr.block ∉ ids)
    (shape : RecordShape m p fuel a c r path) (cover : ∀ j ∈ path, j ∈ ids)
    (same : TreeIdentity op c d) : RecordShape out p fuel a d r path := by
  induction fuel generalizing a c d r path with
  | zero => cases shape
  | succ n ih =>
    obtain ⟨v, virt, vars, base, members⟩ := shape
    refine ⟨v, virt, same.variants.trans vars, same.derivedRoot.trans base, ?_⟩
    rw [same.fields]
    generalize c.fields = fs, r.fields = ts at members ⊢
    induction members with
    | nil => exact .nil
    | @cons f t first fs ts rest head _ tail =>
      have front : ∀ j ∈ first, j ∈ ids := fun j mem => cover j (List.mem_append_left _ mem)
      refine .cons ?_ (tail fun j mem => cover j (List.mem_append_right _ mem))
      cases head with
      | reference ok ref scalar =>
        have sameId : (treeBinding op f).id = f.id := by cases op <;> simp [treeBinding, ref]
        have isRef : (treeBinding op f).isRef = true := by cases op <;> simp [treeBinding, ref]
        exact .reference ⟨sameId.trans ok.same, isRef.trans (ref.symm.trans ok.ref), ok.noBase,
          ok.noVirtual⟩ isRef scalar
      | @scalar x block ok ref edge scalar dtor empty =>
        rw [treeBinding_ordinary op ref]
        have next := edge.after image outside (front x.block List.mem_cons_self)
        refine .scalar ok ref next scalar ?_ ?_
        · exact childDestructor.elim id (fun eq => eq.trans dtor)
        · exact childIdentity.fields.trans (by simp [empty])
      | @record x block name recd below ok ref edge ty found dtor nested =>
        rw [treeBinding_ordinary op ref]
        have next := edge.after image outside (front x.block List.mem_cons_self)
        refine .record ok ref next ty found ?_
          (ih nested (fun j mem => front j (List.mem_cons_of_mem _ mem)) childIdentity)
        exact childDestructor.elim Or.inl (fun eq => by rw [eq]; exact dtor)

/-- Rechecking the layout after a lifetime edit recovers exactly the
    original ordered list, even after failure cleared child destructors. -/
theorem TreeTransition.shape {m out : Memory} {key : ClassKey}
    (h : TreeTransition m key ids op (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b))
    (layout : NestedFields m p key.addr b r ids) :
    NestedFields out p key.addr (classRoot key b op) r ids := by
  have outside := layout.not_mem
  obtain ⟨nested, tree, unique⟩ := layout
  exact .checked nested (recordShape_after (h.image root) outside tree (fun _ mem => mem)
    rootIdentity) unique

/-- Each reference slot survives unbound, while ordinary fields retain
    their old binding. No old reference value is copied into a new object. -/
structure ResetBlock (c d : Block) : Prop where
  phase : d.phase = .reserved
  generation : d.generation = c.generation + 1
  zeroed : d.zeroed = false
  ordinary : ∀ f ∈ c.fields, f.isRef = false → f ∈ d.fields
  reference : ∀ f ∈ c.fields, f.isRef = true → {f with binding := none} ∈ d.fields
  cleared : ∀ f ∈ d.fields, f.isRef = true → f.binding = none

private theorem resetBlock (same : TreeIdentity .reserve c d) (phase : d.phase = .reserved)
    (zeroed : d.zeroed = false) : ResetBlock c d := by
  refine ⟨phase, same.generation, zeroed, ?_, ?_, ?_⟩
  · intro f mem ref
    rw [same.fields]
    exact List.mem_map.mpr ⟨f, mem, treeBinding_ordinary _ ref⟩
  · intro f mem ref
    rw [same.fields]
    exact List.mem_map.mpr ⟨f, mem, by simp [treeBinding, ref]⟩
  · intro f mem ref
    rw [same.fields] at mem
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp mem
    cases flag : g.isRef <;> simp [treeBinding, flag] at ref ⊢

/-- [expr.new]/23, CWG 2721. Before the first argument is evaluated,
    all earlier member values and destructor registrations are gone. -/
theorem TreeTransition.reset {m out : Memory} {key : ClassKey}
    (h : TreeTransition m key ids .reserve (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b))
    (shape : NestedFields m p key.addr b r ids) :
    (∃ d, out.blocks[key.addr.block]? = some (some d) ∧ ResetBlock b d ∧ d.owedAt = none) ∧
    ∀ j ∈ ids, ∃ c d, m.blocks[j]? = some (some c) ∧ out.blocks[j]? = some (some d) ∧
      ResetBlock c d ∧ d.destructor = none ∧ d.cells = ∅ ∧ d.fill = .uninit := by
  have image := h.image root
  refine ⟨⟨_, image.root, resetBlock rootIdentity rfl rfl, rfl⟩, ?_⟩
  intro j mem
  obtain ⟨_, _, _, _, _, edge⟩ := shape.descendant mem
  exact ⟨_, _, edge.present, image.present shape.not_mem mem edge.present,
    resetBlock childIdentity rfl rfl, rfl, rfl, rfl⟩

/-- The coordinate remains addressable, but the storage is not a live
    scalar, an object through which members may be selected, or a target
    for another destructor call. -/
structure TreeGap (m : Memory) (a : Addr) : Prop where
  address : m.address (.loc a) = .ok (.ptr a)
  read : m.load (.loc a) = .error (.ub "object outside its lifetime")
  write : ∀ v, m.write (.loc a) v = .error (.ub "object outside its lifetime")
  select : ∀ f, m.member (.loc a) f = .error (.ub "object outside its lifetime")
  destroy : m.beginDestruction (.loc a) = .error (.ub "destruction outside its lifetime")

private theorem treeGap {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (ix : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (direct : b.arraySite = none) (phase : b.phase = .reserved ∨ b.phase = .ended) :
    TreeGap m a := by
  have inactive := inactive_scalar hb nz ix size single direct (by rcases phase with h|h <;> simp [h])
  have deny : ∀ field, m.member (.loc a) field = .error (.ub "object outside its lifetime") ∧
      m.beginDestruction (.loc a) = .error (.ub "destruction outside its lifetime") := by
    rcases phase with reserved | ended
    · exact reserved_inaccessible hb reserved nz ix (by omega)
    · exact ended_inaccessible hb ended nz ix (by omega)
  exact ⟨(inactive .unit).1, (inactive .unit).2.1, fun v => (inactive v).2.2,
    fun f => (deny f).1, (deny "").2⟩

/-- [basic.life]/6–7. The gap covers every depth, including scalar
    addresses retained before replacement and children that never started. -/
theorem TreeTransition.gap {m out : Memory} {key : ClassKey} {id name : String}
    (h : TreeTransition m key ids op (.ok out)) (owner : ClassOwner p m id name key b r)
    (shape : NestedFields m p key.addr b r ids)
    (closed : op = .reserve ∨ ∃ loc, op = .retire loc) :
    TreeGap out key.addr ∧ ∀ j ∈ ids, TreeGap out ⟨j, 0⟩ := by
  cases owner with
  | @localSlot a b r _ hb _ _ nz ix _ _ _ len _ _ arr pref _ =>
    have image := h.image hb
    refine ⟨?_, ?_⟩
    · rcases closed with rfl | ⟨_, rfl⟩ <;>
        exact treeGap image.root nz ix len pref arr (by simp [classRoot])
    · intro j mem
      obtain ⟨_, _, _, _, _, edge⟩ := shape.descendant mem
      have gt := shape.later mem
      have nonzero : j ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt gt)
      have next := image.present shape.not_mem mem edge.present
      rcases closed with rfl | ⟨_, rfl⟩ <;>
        exact treeGap next nonzero rfl edge.size edge.scalarPrefix edge.arraySite
          (by simp [treeField, classField])

/-- Neither an argument failure nor another unwind after retirement can
    rediscover destructor work from the previous generation. -/
theorem TreeTransition.no_actions {m out : Memory} {key : ClassKey}
    (h : TreeTransition m key ids op (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b)) (single : b.elements = none)
    (shape : NestedFields m p key.addr b r ids)
    (closed : op = .reserve ∨ ∃ loc, op = .retire loc) :
    out.memberActions (.loc key.addr) = [] := by
  have image := h.image root
  have post := h.shape root shape
  have empty : (classRoot key b op).elements = none := by cases op <;> exact single
  simp only [memberActions, image.root, empty, fieldActions, List.filterMap_eq_nil_iff,
    List.mem_reverse]
  intro f mem
  cases ref : f.isRef with
  | true => rfl
  | false =>
    cases bind : f.binding with
    | none => rfl
    | some x =>
      have owns : ownsField (classRoot key b op) x.block = true :=
        List.any_eq_true.mpr ⟨f, mem, by simp [ref, bind]⟩
      have inside := post.covers owns
      obtain ⟨_, _, _, _, _, edge⟩ := shape.descendant inside
      have updated := image.present shape.not_mem inside edge.present
      simp only [Bind.bind, Option.bind_some, updated]
      rcases closed with rfl | ⟨_, rfl⟩ <;> rfl

theorem readyMember_iff {c : Block} :
    readyMember c = true ↔ c.phase = .live ∧
      ∀ name, c.ty = some (.record name) → c.destructor.isSome = true := by
  have phase : (c.phase == .live) = true ↔ c.phase = .live := by cases c.phase <;> decide
  unfold readyMember
  rw [Bool.and_eq_true, phase]
  cases c.ty with
  | none => simp
  | some t => cases t <;> simp

/-- Publication requires completed initialization at every depth. A
    completed class child must already have transferred its destructor,
    including the empty marker for a trivial destructor. -/
theorem TreeTransition.publish {m out : Memory} {key : ClassKey}
    (h : TreeTransition m key ids .publish (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b))
    (outside : key.addr.block ∉ ids) :
    b.phase = .constructing ∧
    out.blocks[key.addr.block]? = some (some {b with phase := .live}) ∧
    (∀ j, j ≠ key.addr.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∀ j ∈ ids, ∃ c, out.blocks[j]? = some (some c) ∧ c.phase = .live ∧
      ∀ name, c.ty = some (.record name) → c.destructor.isSome = true := by
  cases h with
  | change hb allowed ready image =>
    rw [root] at hb
    cases hb
    have complete : ∀ phase, AllowedClassAction phase .publish → phase = .constructing := by
      intro phase action
      cases action
      rfl
    refine ⟨complete _ allowed, image.root, ?_, ?_⟩
    · intro j ne
      by_cases mem : j ∈ ids
      · rw [image.child j ne mem]
        rcases m.blocks[j]? with _ | (_ | _) <;> rfl
      · exact image.other j ne mem
    · intro j mem
      obtain ⟨c, hb, ok⟩ := ready rfl j mem
      exact ⟨c, image.present outside mem hb, readyMember_iff.mp ok⟩

/-- A missing destructor marker blocks publication even for a live child.
    This distinguishes completion from merely reaching the end of its body. -/
theorem TreeTransition.unadopted {m : Memory} {key : ClassKey}
    (root : m.blocks[key.addr.block]? = some (some b)) (building : b.phase = .constructing)
    (mem : j ∈ ids) (hb : m.blocks[j]? = some (some c))
    (ty : c.ty = some (.record name)) (pending : c.destructor = none) :
    TreeTransition m key ids .publish (.error (.unsupported "incomplete class member initialization")) := by
  refine .incomplete root (building.symm ▸ AllowedClassAction.complete) ?_
  intro ready
  obtain ⟨other, lookup, ok⟩ := ready rfl j mem
  rw [hb] at lookup
  cases lookup
  have := (readyMember_iff.mp ok).2 name ty
  simp [pending] at this

/-- [basic.life]/9. Retirement leaves no child destructor pending. A
    nontrivial owner still owes its original lexical destructor call,
    even if its construction was interrupted after only a prefix. -/
theorem TreeTransition.retire {m dead : Memory} {key : ClassKey}
    (h : TreeTransition m key ids (.retire loc) (.ok dead))
    (root : m.blocks[key.addr.block]? = some (some b))
    (shape : NestedFields m p key.addr b r ids) :
    ∃ d, dead.blocks[key.addr.block]? = some (some d) ∧ d.phase = .ended ∧
      d.generation = b.generation ∧ d.owedAt = (if key.dtor.isEmpty then none else some loc) ∧
      (∀ s ss, m.scopes = s :: ss → (key.dtor, Value.loc key.addr) ∈ s.exits →
        key.dtor.isEmpty = false → (key.dtor, Value.loc key.addr) ∈ dead.actions) ∧
      ∀ j ∈ ids, ∃ c e, m.blocks[j]? = some (some c) ∧ dead.blocks[j]? = some (some e) ∧
        e.phase = .ended ∧ e.generation = c.generation ∧ e.destructor = none := by
  have image := h.image root
  refine ⟨_, image.root, rfl, rfl, rfl, ?_, ?_⟩
  · intro s ss scopes pending nontrivial
    exact owed_actions (atLoc := loc) (image.scopes.trans scopes) pending image.root (by simp [classRoot, nontrivial])
  · intro j mem
    obtain ⟨_, _, _, _, _, edge⟩ := shape.descendant mem
    exact ⟨_, _, edge.present, image.present shape.not_mem mem edge.present, rfl, rfl, rfl⟩

/-- A checked retired slot supports another reservation. Neither a
    constructor failure nor explicit destruction discards the shape needed
    to retry, and no ordinary descendant can skip or repeat a generation. -/
theorem TreeTransition.retry {m dead : Memory} {key : ClassKey} {id name : String}
    (h : TreeTransition m key ids (.retire loc) (.ok dead))
    (owner : ClassOwner p m id name key b r) (shape : NestedFields m p key.addr b r ids) :
    ∃ again d, TreeTransition dead key ids .reserve (.ok again) ∧
      ClassOwner p again id name key d r ∧ NestedFields again p key.addr d r ids ∧
      again.scopes = m.scopes ∧ d.phase = .reserved ∧ d.generation = b.generation + 1 ∧
      d.owedAt = none ∧
      ∀ j ∈ ids, ∃ c e, m.blocks[j]? = some (some c) ∧ again.blocks[j]? = some (some e) ∧
        e.phase = .reserved ∧ e.generation = c.generation + 1 ∧ e.destructor = none ∧
        e.cells = ∅ ∧ e.fill = .uninit := by
  have root : m.blocks[key.addr.block]? = some (some b) := by cases owner; assumption
  have before := h.image root
  let ended := classRoot key b (.retire loc)
  let again := dead.editTree key ids ended .reserve
  have after : TreeImage dead again key ids ended .reserve := (treeImage_iff before.root).mpr rfl
  have retry : TreeTransition dead key ids .reserve (.ok again) :=
    .change before.root .retry (by intro impossible; contradiction) after
  refine ⟨_, _, retry, retry.owner (h.owner owner), retry.shape before.root (h.shape root shape),
    after.scopes.trans before.scopes, rfl, rfl, rfl, ?_⟩
  intro j mem
  obtain ⟨_, _, _, _, _, edge⟩ := shape.descendant mem
  have retired := before.present shape.not_mem mem edge.present
  exact ⟨_, _, edge.present, after.present shape.not_mem mem retired, rfl, rfl, rfl, rfl, rfl⟩

end Theseus.Memory
