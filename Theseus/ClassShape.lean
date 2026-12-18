import Theseus.ClassStorage

namespace Theseus.Memory

private def scanMember (m : Memory) (p : Program) (a : Addr)
    (visit : Addr → Block → Record → Option (List Nat)) (f : Member) (t : Param) :
    Option (List Nat) := do
  guard (f.id == t.id && f.isRef == t.isRef && !t.id.startsWith "base:" &&
    !t.id.startsWith "virtual:")
  if f.isRef then
    guard (scalarElement t.ty)
    return []
  let (x, c) ← ordinaryChild m a f t
  match t.ty with
  | .record name =>
    let r ← p.records.find? (·.name == name)
    guard (c.destructor.isNone || c.destructor == some (r.dtor.getD ""))
    return x.block :: (← visit x c r)
  | ty =>
    guard (scalarElement ty && c.destructor.isNone && c.fields.isEmpty)
    return [x.block]

private def scanMembers (m : Memory) (p : Program) (a : Addr)
    (visit : Addr → Block → Record → Option (List Nat)) :
    List Member → List Param → Option (List Nat)
  | [], [] => some []
  | f :: fs, t :: ts => do
    let first ← scanMember m p a visit f t
    return first ++ (← scanMembers m p a visit fs ts)
  | _, _ => none

private def scanTree (m : Memory) (p : Program) :
    Nat → Addr → Block → Record → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, a, b, r => do
    guard (r.virtuals.isEmpty && !r.virtualDtor && b.variants.isNone && b.derivedRoot.isNone)
    scanMembers m p a (scanTree m p fuel) b.fields r.fields

private def classMember (t : Param) : Bool :=
  !t.isRef && match t.ty with | .record _ => true | _ => false

/-- Preorder block indices of all owned descendants of a nested record.
    A completed, ended or reserved object has the same storage shape.
    The caller checks ownership of the complete object and its exit. -/
def nestedFields (m : Memory) (p : Program) (a : Addr) (b : Block) (r : Record) :
    Option (List Nat) := do
  guard (r.fields.any classMember)
  let ids ← scanTree m p (p.records.length + 1) a b r
  guard ids.Nodup
  return ids

/-- The physical child relation is independent of the lifetime phase.
    In particular a failed constructor does not sever these links. -/
structure ChildSlot (m : Memory) (a : Addr) (f : Member) (t : Param) (x : Addr) (c : Block) : Prop where
  binding : f.binding = some x
  present : m.blocks[x.block]? = some (some c)
  start : x.index = 0
  later : a.block < x.block
  storage : c.storage = .member
  position : c.position = some (a.block, f.offset)
  size : c.size = 1
  ty : c.ty = some t.ty
  localDecl : c.localDecl = none
  scalarPrefix : c.scalarPrefix = none
  elements : c.elements = none
  arraySite : c.arraySite = none
  rowSite : c.rowSite = none
  pending : c.pending = none
  whole : c.whole = none
  derivedRoot : c.derivedRoot = none
  variants : c.variants = none

structure OrdinaryMember (f : Member) (t : Param) : Prop where
  same : f.id = t.id
  ref : f.isRef = t.isRef
  noBase : t.id.startsWith "base:" = false
  noVirtual : t.id.startsWith "virtual:" = false

/-- One declaration contributes either no storage, one scalar, or the
    root of a class member followed by its own ordered descendants. -/
inductive MemberShape (m : Memory) (p : Program) (a : Addr)
    (sub : Addr → Block → Record → List Nat → Prop) (f : Member) (t : Param) :
    List Nat → Prop where
  | reference : OrdinaryMember f t → f.isRef = true → scalarElement t.ty = true →
      MemberShape m p a sub f t []
  | scalar : OrdinaryMember f t → f.isRef = false → ChildSlot m a f t x c →
      scalarElement t.ty = true → c.destructor = none → c.fields = [] →
      MemberShape m p a sub f t [x.block]
  | record : OrdinaryMember f t → f.isRef = false → ChildSlot m a f t x c →
      t.ty = .record name → p.records.find? (·.name == name) = some r →
      (c.destructor = none ∨ c.destructor = some (r.dtor.getD "")) → sub x c r ids →
      MemberShape m p a sub f t (x.block :: ids)

inductive MembersShape (m : Memory) (p : Program) (a : Addr)
    (sub : Addr → Block → Record → List Nat → Prop) :
    List Member → List Param → List Nat → Prop where
  | nil : MembersShape m p a sub [] [] []
  | cons : MemberShape m p a sub f t first → MembersShape m p a sub fs ts rest →
      MembersShape m p a sub (f :: fs) (t :: ts) (first ++ rest)

/-- The bound limits by-value nesting depth, independently of the
    number of siblings. Each record must have exactly the declared fields. -/
def RecordShape (m : Memory) (p : Program) : Nat → Addr → Block → Record → List Nat → Prop
  | 0, _, _, _, _ => False
  | n + 1, a, b, r, ids =>
    r.virtuals = [] ∧ r.virtualDtor = false ∧ b.variants = none ∧ b.derivedRoot = none ∧
      MembersShape m p a (RecordShape m p n) b.fields r.fields ids

inductive NestedFields (m : Memory) (p : Program) (a : Addr) (b : Block) (r : Record) :
    List Nat → Prop where
  | checked : (∃ t ∈ r.fields, t.isRef = false ∧ ∃ name, t.ty = .record name) →
      RecordShape m p (p.records.length + 1) a b r ids → ids.Nodup → NestedFields m p a b r ids

private theorem guard_iff {P : Prop} [Decidable P] {f : Unit → Option α} :
    ((guard P : Option Unit).bind f = some x) ↔ P ∧ f () = some x := by
  by_cases h : P <;> simp [guard, h]
  intro impossible
  cases impossible

theorem ordinaryChild_iff :
    ChildSlot m a f t x c ↔ ordinaryChild m a f t = some (x, c) := by
  constructor
  · intro h
    cases h
    simp [ordinaryChild, guard_iff, *]
  · intro h
    cases bind : f.binding with
    | none => simp [ordinaryChild, bind] at h
    | some y =>
      rcases hb : m.blocks[y.block]? with _ | (_ | d) <;> simp [ordinaryChild, guard_iff, bind, hb, and_assoc] at h
      obtain ⟨start, later, kind, pos, size, ty, own, pref, elems, arr, row, pending, whole, root,
        variants, rfl, rfl⟩ := h
      exact ⟨bind, hb, start, later, kind, pos, size, ty, own, pref, elems, arr, row, pending,
        whole, root, variants⟩

private theorem memberShape_iff {m : Memory} {p : Program} {a : Addr} {f : Member} {t : Param}
    {sub : Addr → Block → Record → List Nat → Prop}
    {visit : Addr → Block → Record → Option (List Nat)}
    (child : ∀ x c r ids, sub x c r ids ↔ visit x c r = some ids) :
    MemberShape m p a sub f t ids ↔ scanMember m p a visit f t = some ids := by
  constructor
  · intro h
    cases h with
    | reference ok ref scalar =>
      obtain ⟨id, same, base, virt⟩ := ok
      simp [scanMember, guard_iff, id, ← same, base, virt, ref, scalar]
    | scalar ok ref edge scalar dtor fields =>
      obtain ⟨id, same, base, virt⟩ := ok
      cases ht : t.ty <;> simp [ht, scalarElement] at scalar <;>
        simp [scanMember, guard_iff, id, ← same, base, virt, ref, ordinaryChild_iff.mp edge,
          ht, scalarElement, dtor, fields]
    | record ok ref edge ty reg dtor recursed =>
      obtain ⟨id, same, base, virt⟩ := ok
      rcases dtor with dtor | dtor <;>
        simp [scanMember, guard_iff, id, ← same, base, virt, ref, ordinaryChild_iff.mp edge, ty,
          reg, (child _ _ _ _).mp recursed, dtor]
  · intro h
    simp [scanMember, guard_iff] at h
    obtain ⟨⟨⟨⟨id, same⟩, base⟩, virt⟩, h⟩ := h
    have ok : OrdinaryMember f t := ⟨id, same, by simpa using base, by simpa using virt⟩
    cases ref : f.isRef with
    | true =>
      simp [ref, guard_iff] at h
      obtain ⟨scalar, rfl⟩ := h
      exact .reference ok ref scalar
    | false =>
      simp only [ref, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨x, c⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      have edge := ordinaryChild_iff.mpr hb
      cases ht : t.ty <;> simp only [ht] at h
      case record name =>
        obtain ⟨r, found, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨dtor, h⟩ := guard_iff.mp h
        obtain ⟨below, visitOk, eq⟩ := Option.bind_eq_some_iff.mp h
        cases eq
        exact .record ok ref edge ht found dtor ((child _ _ _ _).mpr visitOk)
      all_goals
        obtain ⟨⟨⟨scalar, dtor⟩, fields⟩, eq⟩ := guard_iff.mp h
        cases eq
        exact .scalar ok ref edge (ht.symm ▸ scalar) dtor fields

private theorem membersShape_iff {m : Memory} {p : Program} {a : Addr}
    {fs : List Member} {ts : List Param}
    {sub : Addr → Block → Record → List Nat → Prop}
    {visit : Addr → Block → Record → Option (List Nat)}
    (child : ∀ x c r ids, sub x c r ids ↔ visit x c r = some ids) :
    MembersShape m p a sub fs ts ids ↔ scanMembers m p a visit fs ts = some ids := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons first _ rest => simp [scanMembers, (memberShape_iff child).mp first, rest]
  · intro h
    induction fs generalizing ts ids with
    | nil =>
      cases ts <;> simp [scanMembers] at h
      cases h
      exact .nil
    | cons f fs ih =>
      cases ts <;> simp [scanMembers, Option.bind_eq_some_iff] at h
      obtain ⟨first, head, rest, tail, rfl⟩ := h
      exact .cons ((memberShape_iff child).mpr head) (ih tail)

private theorem recordShape_iff {m : Memory} {p : Program} {a : Addr} {b : Block} {r : Record} :
    RecordShape m p fuel a b r ids ↔ scanTree m p fuel a b r = some ids := by
  induction fuel generalizing a b r ids with
  | zero => simp [RecordShape, scanTree]
  | succ n ih =>
    have visit := @membersShape_iff ids m p a b.fields r.fields (RecordShape m p n) (scanTree m p n)
      (fun _ _ _ _ => ih)
    simp [RecordShape, scanTree, guard_iff, visit, and_assoc]

private theorem classMember_iff {t : Param} :
    classMember t = true ↔ t.isRef = false ∧ ∃ name, t.ty = .record name := by
  cases ty : t.ty <;> simp [classMember, ty]

theorem nestedFields_iff {m : Memory} {p : Program} {a : Addr} {b : Block} {r : Record} :
    NestedFields m p a b r ids ↔ m.nestedFields p a b r = some ids := by
  simp [nestedFields, guard_iff, List.any_eq_true, classMember_iff]
  constructor
  · rintro ⟨nested, tree, distinct⟩
    rw [recordShape_iff.mp tree]
    simp [nested, distinct, guard]
  · rintro ⟨nested, h⟩
    obtain ⟨found, tree, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨distinct, eq⟩ := guard_iff.mp h
    cases eq
    exact .checked nested (recordShape_iff.mpr tree) distinct

/-- No block can be reached along two different ordinary field paths. -/
theorem NestedFields.nodup (shape : NestedFields m p a b r ids) : ids.Nodup := by
  cases shape
  assumption

private theorem ChildSlot.canonical (edge : ChildSlot m a f t x c) :
    ChildSlot m a f t ⟨x.block, 0⟩ c := by
  rw [← edge.start]
  exact edge

private theorem recordShape_descendant (shape : RecordShape m p fuel a b r ids) (mem : j ∈ ids) :
    ∃ parent f t c, a.block ≤ parent.block ∧ ChildSlot m parent f t ⟨j, 0⟩ c := by
  induction fuel generalizing a b r ids with
  | zero => cases shape
  | succ n ih =>
    obtain ⟨_, _, _, _, members⟩ := shape
    generalize b.fields = fs, r.fields = ts at members
    induction members with
    | nil => contradiction
    | cons head _ tail =>
      rcases List.mem_append.mp mem with here | later
      · cases head with
        | reference => contradiction
        | scalar _ _ edge _ _ _ =>
          obtain rfl := List.mem_singleton.mp here
          exact ⟨_, _, _, _, Nat.le_refl _, edge.canonical⟩
        | record _ _ edge _ _ _ sub =>
          rcases List.mem_cons.mp here with rfl | inside
          · exact ⟨_, _, _, _, Nat.le_refl _, edge.canonical⟩
          · obtain ⟨parent, f, t, c, ge, child⟩ := ih sub inside
            exact ⟨parent, f, t, c, Nat.le_trans (Nat.le_of_lt edge.later) ge, child⟩
      · exact tail later

/-- Every entry is backed by a checked member block at the indicated
    coordinate. A reference binding alone cannot justify an entry. -/
theorem NestedFields.descendant (shape : NestedFields m p a b r ids) (mem : j ∈ ids) :
    ∃ parent f t c, a.block ≤ parent.block ∧ ChildSlot m parent f t ⟨j, 0⟩ c := by
  cases shape with
  | checked _ tree _ => exact recordShape_descendant tree mem

theorem NestedFields.later (shape : NestedFields m p a b r ids) (mem : j ∈ ids) :
    a.block < j := by
  obtain ⟨_, _, _, _, ge, edge⟩ := shape.descendant mem
  exact Nat.lt_of_le_of_lt ge edge.later

theorem NestedFields.not_mem (shape : NestedFields m p a b r ids) : a.block ∉ ids :=
  fun mem => (Nat.lt_irrefl _) (shape.later mem)

private theorem MembersShape.covers (shape : MembersShape m p a sub fs ts ids)
    (mem : f ∈ fs) (ref : f.isRef = false) (binding : f.binding = some x) : x.block ∈ ids := by
  induction shape with
  | nil => contradiction
  | cons head _ tail =>
    rcases List.mem_cons.mp mem with rfl | later
    · apply List.mem_append_left
      cases head with
      | reference _ yes _ => simp [yes] at ref
      | scalar _ _ edge _ _ _ | record _ _ edge _ _ _ _ =>
        cases Option.some.inj (edge.binding.symm.trans binding)
        exact List.mem_cons_self
    · exact List.mem_append_right _ (tail later)

/-- In particular the complete direct ordinary footprint is included. -/
theorem NestedFields.covers (shape : NestedFields m p a b r ids)
    (owns : ownsField b j = true) : j ∈ ids := by
  obtain ⟨_, ⟨_, _, _, _, fields⟩, _⟩ := shape
  simp only [ownsField, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Option.any_eq_true, beq_iff_eq] at owns
  obtain ⟨f, mem, ref, x, binding, rfl⟩ := owns
  exact fields.covers mem ref binding

/-- The flat and nested routes cannot accept the same class slot. -/
theorem NestedFields.not_flat (shape : NestedFields m p a b r ids) :
    m.flatFields a b r = false := by
  obtain ⟨⟨t, mem, _, name, ty⟩, _, _⟩ := shape
  cases flat : m.flatFields a b r with
  | false => rfl
  | true =>
    simp only [flatFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at flat
    have pair : t ∈ (b.fields.zip r.fields).map Prod.snd := by
      rwa [List.map_snd_zip (Nat.le_of_eq flat.1.2.symm)]
    obtain ⟨⟨f, g⟩, there, rfl⟩ := List.mem_map.mp pair
    have scalar : scalarElement g.ty = true := (flat.2 (f, g) there).1.2
    change g.ty = .record name at ty
    simp [ty, scalarElement] at scalar

end Theseus.Memory
