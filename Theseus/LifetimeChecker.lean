import Theseus.LifetimeSyntax

/-! The checker reads a class table and a root declaration. It inspects
static layouts and follows by-value fields, without evaluating a constructor,
consulting a store, or collecting a lifetime trace. -/
namespace Theseus.Lifetime

structure CheckedClass (p : Program) (allow : Bool) (c : Class) : Prop where
  record : p.records.find? (·.name == c.name) = some c.record
  construct : p.funcs.find? (·.name == ctor c.name) = some c.construct
  destruct : p.funcs.find? (·.name == dtor c.name) = some c.destruct
  plain : ∀ n ∈ c.members, ordinary n = true
  unique : c.members.Nodup
  layout : layoutOK p.records c.members = true
  esc : c.escape = true → allow = true
  barrier : p.funcs.any (fun f => f.name == dtor c.name && f.nonThrowing) = false

/- The storage bound pays for each direct field and a constant number of
fresh blocks per activation. It includes children whose construction may
be skipped because of an earlier failure. -/
mutual
  inductive CheckedTree (p : Program) (allow : Bool) : String → Nat → Prop where
    | node (c : Class) (children : Nat) : CheckedClass p allow c →
        CheckedList p allow c.members children →
        CheckedTree p allow c.name (c.members.length + 5 + children)
  inductive CheckedList (p : Program) (allow : Bool) : List String → Nat → Prop where
    | nil : CheckedList p allow [] 0
    | cons : CheckedTree p allow n cost → CheckedList p allow ns tail →
        CheckedList p allow (n :: ns) (cost + tail)
end

/-- All by-value dependencies and the root have returning constructor
bodies. This is a property of record and method declarations only. -/
inductive Returns (p : Program) : String → Prop where
  | node (c : Class) :
      p.records.find? (·.name == c.name) = some c.record →
      p.funcs.find? (·.name == ctor c.name) = some c.construct →
      c.fail = false → (∀ n ∈ c.members, Returns p n) → Returns p c.name

inductive Verified (p : Program) : Prop where
  | root (c : Class) (children : Nat) (allow : Bool) :
      p.funcs.find? (·.name == "main") = some (entry c.name) →
      p.funcs.find? (·.name == helper.name) = some helper →
      p.moduleLink = none →
      CheckedClass p allow c → CheckedList p allow c.members children →
      3 + c.members.length + 5 + children ≤ 2^31 →
      (allow = true → ¬ Returns p c.name) → Verified p

variable {table : List Class} {root n : String} {c : Class} {allow : Bool}

private theorem method_name (pre s t : String) : ((pre ++ s) == (pre ++ t)) = (s == t) := by
  apply Bool.eq_iff_iff.mpr
  simp [String.append_right_inj]

private theorem not_prefix (n : String) :
    ("main" == ctor n) = false ∧ (helper.name == ctor n) = false ∧
    ("main" == dtor n) = false ∧ (helper.name == dtor n) = false ∧
    ∀ s, (ctor s == dtor n) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq, ctor, dtor]
  refine ⟨?_, ?_, ?_, ?_, fun s => ?_⟩ <;> intro eq <;>
    have h := congrArg String.toList eq <;> simp only [String.toList_append] at h <;>
    cases h

private theorem static_lookup (hit : table.find? (·.name == n) = some c) (root : String) :
    (program table root).records.find? (·.name == c.name) = some c.record ∧
    (program table root).funcs.find? (·.name == ctor c.name) = some c.construct ∧
    (program table root).funcs.find? (·.name == dtor c.name) = some c.destruct := by
  have name : c.name = n := by simpa using List.find?_some hit
  subst n
  obtain ⟨mainC, writeC, mainD, writeD, sep⟩ := not_prefix c.name
  have lookupC : (fun t : Class => t.construct.name == ctor c.name) = fun t => t.name == c.name :=
    funext fun t => method_name "C." t.name c.name
  have lookupD : (fun t : Class => t.destruct.name == dtor c.name) = fun t => t.name == c.name :=
    funext fun t => method_name "D." t.name c.name
  have skip : (table.map Class.construct).find? (·.name == dtor c.name) = none := by
    apply List.find?_eq_none.mpr
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    exact Bool.not_eq_true _ |>.mpr (sep t.name)
  have record := congrArg (Option.map Class.record) hit
  constructor
  · rw [program, List.find?_map]
    exact record
  simp only [program, List.find?_cons, show (entry root).name = "main" from rfl,
    mainC, mainD, writeC, writeD,
    List.find?_append, skip, List.find?_map, Function.comp_def, lookupC, lookupD, hit]
  exact ⟨rfl,rfl⟩

private def classOK (table : List Class) (allow : Bool) (c : Class) : Bool :=
  c.members.all ordinary && decide c.members.Nodup &&
  layoutOK (table.map Class.record) c.members && (!c.escape || allow)

private theorem checked_class (root : String) (hit : table.find? (·.name == n) = some c)
    (ok : classOK table allow c = true) : CheckedClass (program table root) allow c := by
  obtain ⟨recFound, ctorFound, dtorFound⟩ := static_lookup hit root
  simp only [classOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨plain, unique⟩, layout⟩, esc⟩ := ok
  refine ⟨recFound, ctorFound, dtorFound, plain, unique, layout, ?_, ?_⟩
  · intro eq
    simpa [eq] using esc
  · simp [program, entry, helper, Class.construct, Class.destruct, method]

private def cost (table : List Class) (allow : Bool) : Nat → String → Option Nat
  | 0, _ => none
  | d+1, name => do
      let c ← table.find? (·.name == name)
      guard (classOK table allow c)
      let counts ← c.members.mapM (cost table allow d)
      return c.members.length + 5 + counts.sum

private theorem checked_list {p : Program} {fn : String → Option Nat} {ns : List String}
    {counts : List Nat} (tree : ∀ n k, fn n = some k → CheckedTree p allow n k)
    (ok : ns.mapM fn = some counts) : CheckedList p allow ns counts.sum := by
  induction ns generalizing counts with
  | nil => simp at ok; subst counts; exact .nil
  | cons n ns ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at ok
    obtain ⟨k, hk, tail, rest, rfl⟩ := ok
    rw [List.sum_cons]
    exact .cons (tree n k hk) (ih rest)

private theorem checked_tree (root : String) (d : Nat) (n : String) (k : Nat)
    (ok : cost table allow d n = some k) : CheckedTree (program table root) allow n k := by
  induction d generalizing n k with
  | zero => contradiction
  | succ d ih =>
    simp [cost, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨c, hit, good, counts, kids, rfl⟩ := ok
    have name : c.name = n := by simpa using List.find?_some hit
    subst n
    exact .node c counts.sum (checked_class root hit good) (checked_list ih kids)

/-- Search by-value dependencies for an unconditional throw, without
determining which constructor will fail first. -/
private def hasThrow (table : List Class) : Nat → String → Bool
  | 0, _ => false
  | d+1, name =>
      (table.find? (·.name == name)).any fun c =>
        c.fail || c.members.any (hasThrow table d)

private theorem no_return (root : String) (d : Nat) (n : String)
    (h : hasThrow table d n = true) : ¬ Returns (program table root) n := by
  induction d generalizing n with
  | zero => contradiction
  | succ d ih =>
    intro ret
    cases ret with
    | node b rb cb ok kids =>
      simp only [hasThrow, Option.any_eq_true, Bool.or_eq_true, List.any_eq_true] at h
      obtain ⟨c, hit, witness⟩ := h
      have name : c.name = b.name := by simpa using List.find?_some hit
      obtain ⟨rc, cc, _⟩ := static_lookup hit root
      rw [name, rb] at rc
      rw [name, cb] at cc
      have members : b.members = c.members := by
        have same := congrArg (List.map Param.id) (congrArg Record.fields (Option.some.inj rc))
        simpa [Class.record, List.map_map, Function.comp_def, field] using same
      rcases witness with bad | ⟨n, mem, bad⟩
      · have same := congrArg Func.body (Option.some.inj cc)
        simp [Class.construct, method, Class.body, members, lastStmt, ok, bad, throwStmt] at same
      · exact ih n bad (kids n (members.symm ▸ mem))

/-- Elaborate only an accepted table. Unique class names make the table
length a sufficient recursion depth for acyclic by-value containment.
Escaping destructors require an unconditional throw somewhere in the
by-value constructor tree, so cleanup takes place during unwinding. -/
def check (table : List Class) (n : String) : Option Program := do
  guard (decide (table.map Class.name).Nodup)
  let c ← table.find? (·.name == n)
  let allow := hasThrow table table.length n
  guard (classOK table allow c)
  let counts ← c.members.mapM (cost table allow table.length)
  guard (3 + c.members.length + 5 + counts.sum ≤ 2^31)
  return program table n

theorem check_program {p : Program} (h : check table n = some p) : program table n = p := by
  simp [check, guard, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := h
  exact eq

theorem check_accepted (h : (check table n).isSome) :
    check table n = some (program table n) := by
  obtain ⟨p,eq⟩ := Option.isSome_iff_exists.mp h
  rw [check_program eq]
  exact eq

theorem check_sound {p : Program} (h : check table n = some p) : Verified p := by
  simp [check, guard, Option.bind_eq_some_iff] at h
  obtain ⟨_, c, hit, ok, counts, children, room, rfl⟩ := h
  have name : c.name = n := by simpa using List.find?_some hit
  subst n
  exact .root c counts.sum (hasThrow table table.length c.name) rfl rfl rfl (checked_class _ hit ok)
    (checked_list (checked_tree _ _) children) room (no_return _ _ _)
end Theseus.Lifetime
