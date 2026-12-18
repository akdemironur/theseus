import Theseus.LifetimeGraph

/-! Ownership at an arbitrary cut of a finite execution. A member can have
a provisional lexical action, but its *storage* always belongs to the
parent. A reference contributes no ownership edge. -/

namespace Theseus.Owned
open Lifetime

def Tracked (b : Block) : Prop := IsRecord b ∨ b.storage = .member

def record (b : Block) : Bool :=
  match b.ty with
  | some (.record _) => true
  | _ => false

def tracked (b : Block) : Bool := record b || decide (b.storage = .member)

@[simp] theorem record_iff : record b = true ↔ IsRecord b := by
  cases h : b.ty with
  | none => simp [record, IsRecord, h]
  | some t => cases t <;> simp [record, IsRecord, h]

@[simp] theorem tracked_iff : tracked b = true ↔ Tracked b := by simp [tracked, Tracked]

/-- Inspect the actual lexical obligations for one slot. Entries can
remain in a scope after the corresponding block has been released.
Only extant slots are subject to the invariant. -/
def entries (m : Memory) (i : Nat) : List String :=
  m.scopes.flatMap fun s =>
    if s.owned.contains i then s.exits.filterMap fun
      | (d, .loc ⟨j, 0⟩) => if i == j then some d else none
      | _ => none
    else []

def registration (m : Memory) (i : Nat) (b : Block) : Bool :=
  match b.storage with
  | .auto =>
    b.localDecl.isSome && b.destructor.isNone &&
    (m.scopes.flatMap Scope.owned).count i == 1 &&
    (match b.phase with
      | .reserved | .constructing => true
      | _ => (entries m i).length == 1)
  | .member =>
    if record b && decide (b.phase = .live) then
      match b.destructor with
      | none => (entries m i).length == 1
      | some _ => (entries m i).isEmpty && !(m.scopes.flatMap Scope.owned).contains i
    else true
  | _ => false

def Owner (m : Memory) (i : Nat) (b : Block) : Prop :=
  (b.storage = .auto ∧ b.position = none) ∨
  (b.storage = .member ∧ ∃ j off c, b.position = some (j, off) ∧ j < i ∧
    m.blocks[j]? = some (some c) ∧ IsRecord c ∧ FieldLink c.fields i)

def Child (m : Memory) (i : Nat) (b : Block) (f : Member) : Prop :=
  ∃ a c, f.binding = some a ∧ a.index = 0 ∧ i < a.block ∧
    m.blocks[a.block]? = some (some c) ∧ c.storage = .member ∧
    c.position = some (i, f.offset) ∧ c.generation = b.generation

def External (m : Memory) (a : Addr) : Prop :=
  a.index = 0 ∧ ∃ c, m.blocks[a.block]? = some (some c) ∧
    c.storage = .auto ∧ c.ty = some .int ∧ c.phase = .live

structure Node (m : Memory) (i : Nat) (b : Block) : Prop where
  nz : i ≠ 0
  size : b.size = 1
  whole : b.whole = none
  elements : b.elements = none
  pending : b.pending = none
  ids : (b.fields.map Member.id).Nodup
  offsets : (b.fields.map Member.offset).Nodup
  owner : Owner m i b
  children : ∀ f ∈ b.fields, f.isRef = false → Child m i b f
  refs : ∀ f ∈ b.fields, f.isRef = true → ∀ a, f.binding = some a → External m a
  scalar : ¬IsRecord b → b.fields = []
  registered : registration m i b = true

def Forest (m : Memory) : Prop :=
  ∀ i b, m.blocks[i]? = some (some b) → Tracked b → Node m i b

def owner (m : Memory) (i : Nat) (b : Block) : Bool :=
  match b.position with
  | none => decide (b.storage = .auto)
  | some (j, _) =>
    decide (b.storage = .member) && j < i && m.blocks[j]?.join.any fun c =>
      record c && c.fields.any fun f => !f.isRef && f.binding.any (·.block == i)

def field (m : Memory) (i : Nat) (b : Block) (f : Member) : Bool :=
  if f.isRef then
    f.binding.all fun a => a.index == 0 && m.blocks[a.block]?.join.any fun c =>
      decide (c.storage = .auto) && decide (c.ty = some .int) && decide (c.phase = .live)
  else
    f.binding.any fun a => a.index == 0 && i < a.block && m.blocks[a.block]?.join.any fun c =>
      decide (c.storage = .member) && c.position == some (i, f.offset) &&
        c.generation == b.generation

def node (m : Memory) (i : Nat) (b : Block) : Bool :=
  i != 0 && b.size == 1 && b.whole.isNone && b.elements.isNone && b.pending.isNone &&
  decide (b.fields.map Member.id).Nodup && decide (b.fields.map Member.offset).Nodup &&
  owner m i b && b.fields.all (field m i b) && (record b || b.fields.isEmpty) &&
  registration m i b

def forest (m : Memory) : Bool :=
  m.blocks.toList.zipIdx.all fun (entry, i) =>
    entry.all fun b => !tracked b || node m i b

variable {m : Memory} {i j k : Nat} {b c : Block} {f : Member}

theorem owner_sound (h : owner m i b = true) : Owner m i b := by
  cases pos : b.position with
  | none => exact .inl ⟨by simpa [owner, pos] using h, pos⟩
  | some pair =>
    obtain ⟨j,off⟩ := pair
    simp [owner, pos, Option.any_eq_true, Option.join_eq_some_iff, List.any_eq_true] at h
    obtain ⟨⟨kind,lt⟩,c,hc,rec',f,mem,ref,a,bind,eq⟩ := h
    exact .inr ⟨kind,j,off,c,pos,lt,hc,rec',f,mem,a,bind,ref,eq⟩

theorem field_child (h : field m i b f = true) (ref : f.isRef = false) : Child m i b f := by
  simp [field, ref, Option.any_eq_true, Option.join_eq_some_iff] at h
  obtain ⟨a,bind,⟨ix,lt⟩,c,hc,⟨kind,pos⟩,gen⟩ := h
  exact ⟨a,c,bind,ix,lt,hc,kind,pos,gen⟩

theorem field_ref (h : field m i b f = true) (ref : f.isRef = true) :
    ∀ a, f.binding = some a → External m a := by
  simp [field, ref, Option.all_eq_true, Option.any_eq_true, Option.join_eq_some_iff] at h
  intro a ha
  obtain ⟨ix,c,hc,⟨kind,ty⟩,live⟩ := h a ha
  exact ⟨ix,c,hc,kind,ty,live⟩

theorem node_sound (h : node m i b = true) : Node m i b := by
  simp [node, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nz,sz⟩,w⟩,e⟩,p⟩,ids⟩,offsets⟩,o⟩,all⟩,ty⟩,reg⟩ := h
  exact ⟨nz,sz,w,e,p,ids,offsets,owner_sound o,
    fun x mem => field_child (all _ mem), fun x mem => field_ref (all _ mem),
    ty.resolve_left,reg⟩

theorem forest_sound (h : forest m = true) : Forest m := by
  intro i b hb tr
  have mem : (some b, i) ∈ m.blocks.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb)
  have ok := List.all_eq_true.mp h _ mem
  exact node_sound (by simpa [tracked_iff.mpr tr] using ok)

/-- Roots are names for storage. Two distinct instances of the very
same declaration need not have distinct classes, methods or effects. -/
def Root (m : Memory) (i : Nat) : Prop :=
  ∃ b, m.blocks[i]? = some (some b) ∧ IsRecord b ∧ b.storage = .auto

def Owns (m : Memory) (i j : Nat) : Prop := Root m i ∧ Contained m i j

theorem Node.link (h : Node m i b) (edge : FieldLink b.fields j) :
    i < j ∧ ∃ c, m.blocks[j]? = some (some c) ∧ c.storage = .member ∧
      c.generation = b.generation ∧ ∃ off, c.position = some (i, off) := by
  obtain ⟨f,mem,a,bind,ref,rfl⟩ := edge
  obtain ⟨x,c,e,_,lt,hc,kind,pos,gen⟩ := h.children f mem ref
  rw [bind] at e
  cases e
  exact ⟨lt,c,hc,kind,gen,_,pos⟩

/-- The model's release theorem now applies to each such tree, even to
its reserved scalar fields. The recursion is on remaining storage. -/
theorem Forest.tree (h : Forest m) (hb : m.blocks[i]? = some (some b))
    (tr : Tracked b) : RecordStorage m i := by
  have aux (fuel : Nat) (bound : m.blocks.size ≤ i + fuel) : RecordStorage m i := by
    induction fuel generalizing i b with
    | zero =>
      have lt := (Array.getElem?_eq_some_iff.mp hb).choose
      omega
    | succ n ih =>
      have info := h i b hb tr
      refine .node hb info.whole info.pending info.elements (fun _ e => (info.link e).1) ?_
      intro j edge
      obtain ⟨lt,c,hc,kind,_⟩ := info.link edge
      exact ih hc (.inr kind) (by omega)
  exact aux m.blocks.size (by omega)

theorem Forest.release (h : Forest m) (path : Owns m i j) :
    (m.endRecord (.loc ⟨i,0⟩)).blocks[j]? = some none := by
  obtain ⟨⟨_,hb,rec',_⟩,desc⟩ := path
  exact (h.tree hb (.inl rec')).released desc

/-- Same-offset witnesses are unique even when their types coincide. -/
private theorem same_field {x y : Member} {xs : List Member}
    (nd : (xs.map Member.offset).Nodup) (hx : x ∈ xs) (hy : y ∈ xs)
    (off : x.offset = y.offset) : x = y := by
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨v,hv⟩ := List.mem_iff_getElem?.mp hy
  have lt := (List.getElem?_eq_some_iff.mp hu).choose
  have eq : u = v :=
    (List.Nodup.getElem?_inj (by simpa using lt) nd).mp (by simp [hu,hv,off])
  rw [eq,hv] at hu
  exact (Option.some.inj hu).symm

/-- A non-reference storage slot has one incoming owner and field. -/
theorem Forest.unique_field (h : Forest m)
    (hb : m.blocks[i]? = some (some b)) (tb : Tracked b)
    (hc : m.blocks[k]? = some (some c)) (tc : Tracked c)
    {x y : Member} (hx : x ∈ b.fields) (hy : y ∈ c.fields)
    (ex : OwnsBlock x j) (ey : OwnsBlock y j) :
    i = k ∧ x = y := by
  obtain ⟨a,ax,xr,rfl⟩ := ex
  obtain ⟨d,dy,yr,eq⟩ := ey
  obtain ⟨_,_,b1,_,_,s,_,p,_⟩ := (h _ _ hb tb).children _ hx xr
  obtain ⟨_,_,b2,_,_,t,_,q,_⟩ := (h _ _ hc tc).children _ hy yr
  rw [ax] at b1
  rw [dy] at b2
  cases b1; cases b2
  rw [eq,s] at t
  cases t
  rw [p] at q
  obtain ⟨rfl,off⟩ := Prod.mk.inj (Option.some.inj q)
  rw [hb] at hc
  cases hc
  exact ⟨rfl,same_field (h _ _ hb tb).offsets hx hy off⟩

theorem extend {r : Nat} (path : Contained m r i) (more : Contained m i j) :
    Contained m r j := by
  induction path with
  | self => exact more
  | field here edge _ ih => exact .field here edge (ih more)

/-- Following the parent links backwards must find an allocated automatic
record. The parent and the field are recovered from the current store. -/
theorem Forest.root (h : Forest m) (hb : m.blocks[i]? = some (some b)) (tr : Tracked b) :
    ∃ r, Owns m r i := by
  induction i using Nat.strongRecOn generalizing b with
  | ind i ih =>
    rcases (h _ _ hb tr).owner with ⟨auto,_⟩ | ⟨_,j,off,c,_,lt,hc,rec',edge⟩
    · exact ⟨i,⟨_,hb,tr.resolve_right (by simp [auto]),auto⟩,.self⟩
    · obtain ⟨r,root,path⟩ := ih j lt hc (.inl rec')
      exact ⟨r,root,extend path (.field hc edge .self)⟩

/-- Sharing a generation across one tree does not imply sharing it
across the forest. No bound on previous reuses occurs here. -/
theorem Forest.descendant (h : Forest m) (path : Contained m i j)
    (hb : m.blocks[i]? = some (some b)) (tr : Tracked b) :
    ∃ c, m.blocks[j]? = some (some c) ∧ Tracked c ∧ c.generation = b.generation := by
  induction path generalizing b with
  | self => exact ⟨_,hb,tr,rfl⟩
  | field here edge _ ih =>
    rw [hb] at here
    cases here
    obtain ⟨_,c,hc,kind,gen,_⟩ := (h _ _ hb tr).link edge
    obtain ⟨d,hd,td,gd⟩ := ih hc (.inr kind)
    exact ⟨d,hd,td,gd.trans gen⟩

/-- [basic.stc.inherit] The concrete position used by the machine to
promote a result or recognize a subobject agrees with its storage root. -/
theorem Forest.position (h : Forest m) (path : Owns m i j) :
    ∃ off, m.rootPosition m.blocks.size j = some (i,off) := by
  obtain ⟨⟨b,hb,ty,kind⟩,desc⟩ := path
  have pos := ((h _ _ hb (.inl ty)).owner.resolve_right (by simp [kind])).2
  suffices aux : ∀ r d, (∀ n, i < n → m.rootPosition n i = some (r,d)) →
      ∃ e, ∀ n, j < n → m.rootPosition n j = some (r,e) by
    have lt : j < m.blocks.size :=
      (Array.getElem?_eq_some_iff.mp (h.descendant desc hb (.inl ty)).choose_spec.1).choose
    obtain ⟨e,info⟩ := aux i 0 (by
      intro n lim; cases n with
      | zero => omega
      | succ n => simp [Memory.rootPosition,hb,pos])
    exact ⟨e,info _ lt⟩
  have tr : Tracked b := .inl ty
  clear kind pos ty
  induction desc generalizing b with
  | self => exact fun _ d info => ⟨d,info⟩
  | field here edge _ ih =>
    rw [hb] at here
    cases here
    obtain ⟨lt,c,hc,storage,_,off,pos⟩ := (h _ _ hb tr).link edge
    intro r d info
    apply ih c hc (.inr storage) r (d + off)
    intro n lim
    cases n with
    | zero => omega
    | succ n => simp [Memory.rootPosition,hc,pos,info n (by omega)]

theorem Forest.separated (h : Forest m) (left : Owns m i j) (right : Owns m k j) : i = k := by
  obtain ⟨_,a⟩ := h.position left
  obtain ⟨_,b⟩ := h.position right
  rw [a] at b
  exact (Prod.mk.inj (Option.some.inj b)).1

/-- A reference can be shared between disjoint trees but cannot collapse
their ownership paths or carry a destructor obligation. -/
theorem Forest.borrowed (h : Forest m) (ref : External m a) (tree : Owns m i a.block) : False := by
  obtain ⟨_,b,hb,kind,ty,_⟩ := ref
  obtain ⟨⟨_,hc,rec',_⟩,desc⟩ := tree
  obtain ⟨_,hd,tr,_⟩ := h.descendant desc hc (.inl rec')
  rw [hb] at hd
  cases hd
  simp [Tracked,IsRecord,kind,ty] at tr

end Theseus.Owned
