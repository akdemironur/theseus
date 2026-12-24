import Theseus.Memory
import Theseus.GuardOrder

/-! Executable storage checks and properties used by the machine and its clients. -/

namespace Theseus.Memory

theorem constantContext_active (m : Memory) : m.constantContext.inConstant = true := by
  simp [constantContext, inConstant, constantFloor]

/-- Materialization alone transfers no ownership. A failed initialization
    must unwind its already constructed temporaries in their original order. -/
def markExtension (m : Memory) (obj : Value) : Except Fault Memory := do
  let (id, inner, outer, rest) ← m.extensionTarget obj
  return { m with scopes := {inner with extended := id :: inner.extended} :: outer :: rest }

/-- Stable separation by complete object identity. Ownership and actions
    each have their own order, which may differ from reservation order. -/
def moveSelected (m : Memory) (inner outer : Scope) (rest : List Scope)
    (selected : Nat → Bool) : Memory :=
  let (owned, localIds) := inner.owned.partition selected
  let (moves, stays) := inner.exits.partition (selectedCleanup selected)
  let inner' := {inner with owned := localIds, exits := stays, extended := []}
  let outer' := {outer with owned := owned ++ outer.owned, exits := moves ++ outer.exits}
  {m with scopes := inner' :: outer' :: rest}

/-- A named object always brings its own result storage. -/
def promote (m : Memory) (obj : Value) : Except Fault Memory := do
  let (id, inner, outer, rest) ← m.extensionTarget obj
  return m.moveSelected inner outer rest (movesWith inner id)

/-- A reference can select an existing object or even a call result.
    Only executed qualifying materializations move, never the borrowed
    address just because it happens to be the value of the initializer. -/
def commitMarked (m : Memory) : Except Fault Memory :=
  match m.scopes with
  | inner :: outer :: rest =>
    .ok (m.moveSelected inner outer rest inner.extended.contains)
  | _ => .error (.unsupported "no enclosing scope")

theorem relative_self (m : Memory) (a : Addr) :
    m.relative a a = some (a.index, a.index) := by simp [relative]

/-- On failure, a completed element still needs its extended referents
    throughout destruction. Leave ordinary temporaries ahead of the array
    and older objects in place. No scope acquires any new cleanup. -/
def orderRollback (m : Memory) (root : Option Nat) : Memory :=
  match root, m.scopes with
  | some id, s :: rest =>
    let owned := orderGuard (· == id) s.extended.contains s.owned
    let exits := orderGuard (selectedCleanup (· == id))
      (selectedCleanup s.extended.contains) s.exits
    { m with scopes := {s with owned, exits} :: rest }
  | _, _ => m

def attachElement (m : Memory) (arr element : Value) : Except Fault Memory := do
  let out ← m.recordElement arr element
  return out.orderRollback (out.rollbackTarget arr)

private theorem exits_sublist (ids : List Nat) (pending : List (String × Value)) :
    pending.Sublist (interleaveExits ids pending) := by
  induction ids generalizing pending with
  | nil => cases pending <;> exact List.Sublist.refl _
  | cons id ids ih =>
    cases pending with
    | nil => exact .slnil
    | cons e es =>
      obtain ⟨fn, obj⟩ := e
      simp only [interleaveExits]
      split
      · exact .cons_cons _ (ih es)
      · exact .cons _ (ih _)

/-- [basic.life]/9. A missing nontrivial object must still reach its
    implicit destructor check. Its registration remains between the same
    surviving exits, including when scalar retirements are interleaved. -/
theorem active_exits {m : Memory} {s : Scope} {ss : List Scope}
    (scopes : m.scopes = s :: ss) :
    (s.exits.filter fun (_, v) => match v with
      | .loc a => m.blocks[a.block]?.join.any fun b => b.phase != .ended || b.owedAt.isSome
      | _ => false).Sublist m.actions := by
  rw [actions, scopes]
  exact exits_sublist _ _

theorem owed_actions {m : Memory} {s : Scope} {ss : List Scope} {a : Addr} {d : String}
    (scopes : m.scopes = s :: ss) (pending : (d, Value.loc a) ∈ s.exits)
    (present : m.blocks[a.block]? = some (some b)) (due : b.owedAt = some atLoc) :
    (d, Value.loc a) ∈ m.actions := by
  apply (active_exits scopes).subset
  exact List.mem_filter.mpr ⟨pending, by simp [present, due]⟩

/-- [basic.life]/6–7, [basic.stc.inherit]/1. A finished subobject
    retains its storage, location and bounds during sibling teardown.
    Revoke the entire initialized prefix and the destructor obligation.
    A complete object releases its storage at the end of cleanup. -/
def finishDestruction (m : Memory) (obj : Value) : Memory :=
  match obj with
  | .loc a =>
    match m.blocks[a.block]? with
    | some (some b) =>
      if b.storage = .member then
        let ended := {b with phase := .ended, scalarPrefix := none, destructor := none}
        {m with blocks := m.blocks.setIfInBounds a.block (some ended)}
      else m.endRecord obj
    | _ => m.endRecord obj
  | _ => m.endRecord obj

theorem completed_iff : m.completed? obj = some t ↔ Completed m obj t := by
  constructor
  · intro h
    cases obj <;> try contradiction
    rename_i a
    cases hs : m.scopes with
    | nil => simp [completed?, hs] at h
    | cons scope rest =>
      rcases hb : m.blocks[a.block]? with _ | (_ | b) <;> simp [completed?, hs, hb] at h
      obtain ⟨⟨nz, first, single, root, auto, live, owned⟩, h⟩ := h
      cases hd : scope.exits.find? (exitsAt a) <;> simp [hd] at h
      cases h
      exact ⟨rfl, hs, hb, nz, first, single, root, auto, live, owned, by simp [hd]⟩
  · cases t
    rintro ⟨rfl, hs, hb, nz, first, single, root, auto, live, owned, hd⟩
    simp only at hs hb nz first single root auto live owned hd
    simp [completed?, hs, hb, nz, first, single, root, auto, live, owned, hd]

/-- Transfer changes just the storage authority and schedules exactly
    the same destructor under its new owner. An empty name still calls
    for subobject cleanup. -/
theorem transfer_spec (h : Completed m obj t) (dest : Storage) :
    let out := m.transfer t dest
    out.blocks[t.addr.block]? =
      some (some {t.block with storage := dest, destructor := some t.dtor}) ∧
    out.blocks.size = m.blocks.size ∧ out.scopes = t.detach :: t.rest ∧
    t.addr.block ∉ t.detach.owned ∧
    (∀ e ∈ t.detach.exits, exitsAt t.addr e = false) ∧
    ∀ j, j ≠ t.addr.block → out.blocks[j]? = m.blocks[j]? := by
  have bound := (Array.getElem?_eq_some_iff.mp h.block).choose
  refine ⟨by simp [transfer, bound], by simp [transfer], rfl,
    by simp [ResultSlot.detach], ?_, fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩
  intro e he
  simpa [ResultSlot.detach] using (List.mem_filter.mp he).2

theorem baseCast_null (m : Memory) (path : List (String × Bool)) :
    m.baseCast path (.ptr .null) = .ok (.ptr .null) := by rfl

/-- A shared edge forgets how we reached the most-derived object, including
    when later projections select non-virtual bases inside the shared base. -/
theorem baseCast_shared (m : Memory) (x y : Addr) (name : String) (tail : List (String × Bool))
    (sameRoot : m.mostDerived (.loc x) = m.mostDerived (.loc y)) :
    m.baseCast ((name, true) :: tail) (.loc x) = m.baseCast ((name, true) :: tail) (.loc y) := by
  simp [baseCast, List.foldlM_cons, Memory.baseStep, sameRoot]

/-- Matching the back-link prevents a first data member at offset zero
    from being mistaken for the result of taking the array's address. -/
def completeExtent (m : Memory) (id : Nat) : Option (Nat × Nat) := do
  let some b ← m.blocks[id]? | none
  match b.position with
  | none => if 0 < b.size then some (id, b.size) else none
  | some (root, offset) =>
    let some owner ← m.blocks[root]? | none
    if offset = 0 ∧ b.size = 1 ∧ owner.whole = some ⟨id, 0⟩ ∧
        owner.position = none ∧ 0 < owner.size then some (root, 1)
    else none

theorem completeExtent_iff {m : Memory} {id root n : Nat} :
    m.completeExtent id = some (root, n) ↔ CompleteExtent m id root n := by
  constructor
  · intro h
    rcases hb : m.blocks[id]? with _ | (_ | b) <;> simp [completeExtent, hb] at h
    cases hp : b.position with
    | none =>
      simp [hp] at h
      obtain ⟨pos, rfl, rfl⟩ := h
      exact .direct hb hp pos
    | some pos =>
      obtain ⟨parent, offset⟩ := pos
      rcases ho : m.blocks[parent]? with _ | (_ | owner) <;> simp [hp, ho] at h
      obtain ⟨⟨rfl, size, back, top, pos⟩, rfl, rfl⟩ := h
      exact .whole hb hp size ho back top pos
  · intro h
    cases h with
    | direct hb hp pos => simp [completeExtent, hb, hp, pos]
    | whole hv hp size ho back top pos => simp [completeExtent, hv, hp, size, ho, back, top, pos]

/-- The first successful address-of on a complete array installs an
    extent-one view and leaves the original element extent intact. -/
theorem arrayAddress_extent {m out : Memory} {a view : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (top : b.position = none)
    (row : b.rowSite = none) (fresh : b.whole = none)
    (h : m.arrayAddress (.loc a) elem n = .ok (out, .ptr view)) :
    view = ⟨m.blocks.size, 0⟩ ∧ CompleteExtent out view.block a.block 1 ∧
    CompleteExtent out a.block a.block b.size := by
  obtain ⟨ha, get⟩ := Array.getElem?_eq_some_iff.mp hb
  have nz : m.blocks.size ≠ 0 := by omega
  by_cases zero : a.block = 0
  · simp [arrayAddress, element, storageAt, zero, Bind.bind, Except.bind] at h
  by_cases within : a.index < b.size
  · by_cases bad : (a.index == 0 && b.ty == some elem && b.size == n) = false
    · simp [arrayAddress, element, storageAt, zero, hb, within, bad, Bind.bind, Except.bind] at h
    have good : (a.index == 0 && b.ty == some elem && b.size == n) = true := by simpa [and_assoc] using bad
    by_cases full : 2^31 ≤ m.blocks.size
    · simp [arrayAddress, element, storageAt, zero, hb, within, good, row, fresh,
        reserve, Bind.bind, Except.bind, full] at h
    simp [arrayAddress, element, storageAt, zero, hb, within, good, row, fresh,
      reserve, Bind.bind, Except.bind, pure, Except.pure, full, nz] at h
    obtain ⟨rfl, rfl⟩ := h
    have pos : 0 < b.size := by omega
    simp [← completeExtent_iff, completeExtent, Nat.lt_succ_of_lt ha, top, pos, Nat.ne_of_lt ha]
  · simp [arrayAddress, element, storageAt, zero, hb, within, Bind.bind, Except.bind] at h

def unspecifiedEq (m : Memory) (a b : Addr) : Bool :=
  match m.completeExtent a.block, m.completeExtent b.block with
  | some (x, n), some (y, k) =>
    x != y && ((a.index == 0 && b.index == k) || (b.index == 0 && a.index == n))
  | _, _ => false

theorem unspecifiedEq_iff {m : Memory} {a b : Addr} :
    m.unspecifiedEq a b = true ↔ UnspecifiedEquality m a b := by
  constructor
  · intro h
    unfold unspecifiedEq at h
    split at h
    · rename_i x n y k ha hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h with ⟨ne, ⟨l, r⟩ | ⟨r, l⟩⟩
      · exact .startEnd (completeExtent_iff.mp ha) (completeExtent_iff.mp hb) ne l r
      · exact .endStart (completeExtent_iff.mp ha) (completeExtent_iff.mp hb) ne l r
    · contradiction
  · intro h
    cases h with
    | startEnd ha hb ne l r | endStart ha hb ne l r =>
      simp [unspecifiedEq, completeExtent_iff.mpr ha, completeExtent_iff.mpr hb, ne, l, r]

theorem unspecifiedEq_symm (m : Memory) (a b : Addr) :
    m.unspecifiedEq a b = m.unspecifiedEq b a := by
  unfold unspecifiedEq
  rcases m.completeExtent a.block with _ | ⟨x, n⟩ <;>
    rcases m.completeExtent b.block with _ | ⟨y, k⟩ <;> simp [bne_comm, Bool.or_comm]

/-- No two views of the same allocation introduce an extra alternative. -/
theorem same_owner_fixed {m : Memory} {a b : Addr}
    (ha : CompleteExtent m a.block owner n) (hb : CompleteExtent m b.block owner k) :
    m.unspecifiedEq a b = false := by
  simp [unspecifiedEq, completeExtent_iff.mpr ha, completeExtent_iff.mpr hb]

private theorem decode_token (a : Addr) (h : a.index < 2^32) : Memory.decode (Memory.token a) = a := by
  simp [Memory.decode, Memory.token, Nat.mul_add_div (by decide : 2^32 > 0),
    Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

/-- [expr.reinterpret.cast] with matching target pointee type. -/
theorem pointer_roundtrip_as {m : Memory} {a : Addr} {target : Option Ty} {v : Value}
    (view : m.canView a target = true) (h : m.toInteger (.ptr a) = .ok v) :
    m.toPointer v target = .ok (.ptr a) := by
  by_cases hr : m.representable a = true
  · simp [toInteger, hr] at h
    cases h
    have hi : a.index < 2^32 := by
      simp [Memory.representable] at hr
      exact hr.1
    simp [toPointer, decode_token a hi, hr, view]
    rfl
  · simp [toInteger, hr] at h
    cases h

theorem pointer_roundtrip {m : Memory} {p v : Value}
    (h : m.toInteger p = .ok v) : m.toPointer v = .ok p := by
  cases p <;> try contradiction
  exact pointer_roundtrip_as rfl h

/-- A write through any alias is visible at the shared location. -/
theorem load_write {m m' : Memory} {loc val : Value}
    (h : m.write loc val = .ok m') (init : val ≠ .uninit) : m'.load loc = .ok val := by
  cases loc <;> simp [write] at h
  case loc a =>
    cases he : m.element a with
    | error _ => simp [he] at h
    | ok b =>
      simp [he] at h
      cases ready : accessFault b a.index <;> simp [ready] at h
      have ready' : accessFault {b with cells := b.cells.insert a.index val} a.index = none := ready
      subst m'
      unfold element storageAt at he
      split at he
      · contradiction
      · rename_i hn
        split at he
        · rename_i b' hb
          simp at he
          subst b'
          split at hn
          · contradiction
          · rename_i hnz
            split at hn
            · rename_i b' hb'
              cases hn
              have hsize := (Array.getElem?_eq_some_iff.mp hb').choose
              simp [load, element, storageAt, hnz, hsize, hb, ready',
                Std.TreeMap.getD_insert_self]
            · contradiction
        · contradiction

/-- An element outside the initialized prefix cannot be read or assigned
    through any glvalue naming its cell, even when it has pre-zeroed storage. -/
theorem scalar_before_lifetime {m : Memory} {a : Addr} {b : Block} {n : Nat}
    (nonnull : a.block ≠ 0) (liveBlock : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some n) (future : n ≤ a.index)
    (v : Value) :
    m.load (.loc a) = .error (.ub "array element outside its lifetime") ∧
    m.write (.loc a) v = .error (.ub "array element outside its lifetime") := by
  simp [load, write, element, storageAt, nonnull, liveBlock, within, accessFault, cellPhase, progress, Nat.not_lt.mpr future]

/-- Each completed scalar initializer is visible to the following clause. -/
theorem load_initItem {m m' : Memory} {a : Addr} {v : Value}
    (h : m.initItem a v = .ok m') (init : v ≠ .uninit) : m'.load (.loc a) = .ok v := by
  cases he : m.element a with
  | error e => simp [initItem, he] at h
  | ok b =>
    cases hp : b.scalarPrefix with
    | none =>
      simp [initItem, he, hp] at h
      exact load_write h init
    | some n =>
      by_cases hn : a.index = n
      · simp [initItem, he, hp, hn] at h
        exact load_write h init
      · simp [initItem, he, hp, hn] at h

section ScalarPrefix

variable {m : Memory} {a : Addr} {b : Block} {k : Nat} {v : Value}

/-- [dcl.init.aggr], [basic.life]/1. For an in-bounds scalar array slot
    with a tracked prefix, only the next initializer can start a lifetime.
    It changes just one cell and the length of the completed prefix. -/
theorem initItem_prefix (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some k) (v : Value) :
    m.initItem a v =
      if a.index = k then
        .ok {m with
          blocks := m.blocks.setIfInBounds a.block
            (some {b with scalarPrefix := some (k+1), cells := b.cells.insert k v})}
      else .error (.unsupported "out-of-order array initialization") := by
  unfold initItem
  simp [element, storageAt, nz, present, within, progress]
  split
  · rename_i eq
    have bound := (Array.getElem?_eq_some_iff.mp present).choose
    rw [eq] at within
    rw [write]
    simp [element, storageAt, nz, bound, within, accessFault, cellPhase, eq,
      Array.setIfInBounds_setIfInBounds]
  · rfl

theorem initItem_prefix_iff (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some k) (v : Value) :
    (∃ out, m.initItem a v = .ok out) ↔ a.index = k := by
  rw [initItem_prefix nz present within progress]
  split <;> simp_all

theorem load_prefix {i : Nat} (nz : a.block ≠ 0)
    (present : m.blocks[a.block]? = some (some b)) (progress : b.scalarPrefix = some k)
    (within : i < b.size) (earlier : i < k) :
    m.load (.loc ⟨a.block, i⟩) = (match b.cells.getD i b.fill with
      | .uninit => .error (.ub "read of indeterminate value")
      | x => .ok x) := by
  rw [load]
  simp [element, storageAt, nz, present, within, accessFault, cellPhase, progress, earlier]
  rfl

end ScalarPrefix

/-- Binding a reference does not allocate storage or change object identity. -/
theorem reference_alias {m m' : Memory} {id : String} {v : Value} {ty : Option Ty}
    (h : m.bind id true v ty = .ok m') :
    m'.lookup id = .ok v ∧ m'.blocks = m.blocks := by
  cases v <;> simp [bind] at h
  case loc a =>
    cases he : m.element a with
    | error _ =>
      simp [he] at h
      cases h
    | ok b =>
      simp [he] at h
      cases hs : m.scopes with
      | nil =>
        simp [Memory.name, hs] at h
        cases h
      | cons s ss =>
        simp [Memory.name, hs] at h
        cases h
        simp [lookup, List.lookup_cons_self]
        rfl

/-- Extending a declaration list prepends exactly the new cleanup actions. -/
theorem fieldActions_append (m : Memory) (first last : List Member) :
    m.fieldActions (first ++ last) = m.fieldActions last ++ m.fieldActions first := by
  simp [fieldActions, List.filterMap_append]

/-- A borrowed field never produces a destructor call for the referent. -/
theorem fieldActions_reference (m : Memory) (f : Member) (h : f.isRef = true) :
    m.fieldActions [f] = [] := by
  simp [fieldActions, h, guard]

/-- The last fully constructed element is the first one to be destroyed,
    even if there is also a pending element. -/
theorem memberActions_last {m : Memory} {arr elem : Addr} {owner child : Block}
    {xs : Array Addr} (h₁ : m.blocks[arr.block]? = some (some owner))
    (h₂ : owner.elements = some (xs.push elem))
    (h₃ : m.blocks[elem.block]? = some (some child)) :
    m.memberActions (.loc arr) =
      (child.destructor.getD "", .loc elem) :: m.elementActions xs := by
  simp [memberActions, h₁, h₂, elementActions, h₃]

/-- Attaching an element changes only its entry and the parent. The
    parent remains under construction with precisely one more completed
    element, even when a lifetime extension changes the rollback order. -/
theorem attachElement_commit {m out : Memory} {parent a : Addr} {b child : Block}
    {xs : Array Addr} (owner : m.blocks[parent.block]? = some (some b))
    (buildingPhase : b.phase = .constructing) (prefixItems : b.elements = some xs)
    (present : m.blocks[a.block]? = some (some child))
    (done : m.attachElement (.loc parent) (.loc a) = .ok out) :
    child.phase = .live ∧ parent.block ≠ a.block ∧ xs.size < b.size ∧
    out.blocks[parent.block]? = some (some {b with elements := some (xs.push a), pending := none}) ∧
    (∀ j, j ≠ a.block → j ≠ parent.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∃ fn, out.blocks[a.block]? = some (some {child with destructor := some fn}) ∧
      out.memberActions (.loc parent) = (fn, .loc a) :: out.elementActions xs := by
  by_cases null : parent.block = 0
  · simp [attachElement, recordElement, Memory.building, storageAt, null, Bind.bind, Except.bind] at done
  have start : m.building (.loc parent) = .ok (parent, b, b.storage == .dynamic true, xs) := by
    simp [Memory.building, storageAt, null, owner, prefixItems, buildingPhase, Bind.bind, Except.bind]
    rfl
  cases hrec : m.recordElement (.loc parent) (.loc a) with
  | error => simp [attachElement, hrec] at done; contradiction
  | ok mid =>
    have same : out.blocks = mid.blocks := by
      simp [attachElement, hrec, Bind.bind, Except.bind] at done
      cases done
      unfold orderRollback
      split <;> rfl
    simp only [recordElement, start, Bind.bind, Except.bind] at hrec
    have get : m.element a = .ok child := by
      cases h : m.element a with
      | error => rw [h] at hrec; contradiction
      | ok c =>
        by_cases hn : a.block = 0
        · simp [element, storageAt, hn] at h
        simp [element, storageAt, hn, present] at h
        split at h <;> cases h
        rfl
    simp [get] at hrec
    rcases hd : detach a m.scopes with f | ⟨fn, scopes⟩ <;> simp [hd] at hrec
    all_goals split at hrec <;> try contradiction
    rename_i valid
    have live : child.phase = .live := by
      have h := valid.1.2
      cases he : child.phase <;> simp [he] at h ⊢ <;> contradiction
    have distinct : parent.block ≠ a.block := by
      intro eq
      rw [eq, present] at owner
      cases owner
      rw [buildingPhase] at live
      contradiction
    have pb := (Array.getElem?_eq_some_iff.mp owner).choose
    have ab := (Array.getElem?_eq_some_iff.mp present).choose
    cases hrec
    have parentAfter : out.blocks[parent.block]? =
        some (some {b with elements := some (xs.push a), pending := none}) := by
      simp [same, pb]
    have childAfter : out.blocks[a.block]? =
        some (some {child with destructor := some fn}) := by
      rw [same, Array.getElem?_setIfInBounds_ne distinct]
      simp [ab]
    refine ⟨live, distinct, valid.2, parentAfter, ?_, fn, childAfter, ?_⟩
    · intro j other outside
      rw [same, Array.getElem?_setIfInBounds_ne (Ne.symm outside),
        Array.getElem?_setIfInBounds_ne (Ne.symm other)]
    · exact memberActions_last parentAfter rfl childAfter

private theorem elementActions_agree {m out : Memory} {xs : Array Addr}
    (same : ∀ x ∈ xs.toList, out.blocks[x.block]? = m.blocks[x.block]?) :
    out.elementActions xs = m.elementActions xs := by
  have keep (x : Addr) (hx : x ∈ xs.toList.reverse) :=
    same x (List.mem_reverse.mp hx)
  unfold elementActions
  generalize xs.toList.reverse = items at keep ⊢
  induction items with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons, keep a List.mem_cons_self,
      ih (fun x hx => keep x (List.mem_cons_of_mem _ hx))]

/-- [except.ctor]/3. With distinct storage for the prior elements,
    attachment adds exactly one cleanup ahead of the old ones. -/
theorem attachElement_cleanup {m out : Memory} {parent a : Addr} {b child : Block}
    {xs : Array Addr} (owner : m.blocks[parent.block]? = some (some b))
    (buildingPhase : b.phase = .constructing) (prefixItems : b.elements = some xs)
    (present : m.blocks[a.block]? = some (some child))
    (apart : ∀ x ∈ xs.toList, x.block ≠ a.block ∧ x.block ≠ parent.block)
    (done : m.attachElement (.loc parent) (.loc a) = .ok out) :
    ∃ fn, out.memberActions (.loc parent) = (fn, .loc a) :: m.memberActions (.loc parent) := by
  obtain ⟨_, _, _, _, stable, fn, _, first⟩ :=
    attachElement_commit owner buildingPhase prefixItems present done
  have same : out.elementActions xs = m.elementActions xs :=
    elementActions_agree fun x hx => stable _ (apart x hx).1 (apart x hx).2
  exact ⟨fn, by rw [first, same]; simp [memberActions, owner, prefixItems]⟩

/-- Even if construction stops inside a member array, its cleanup is
    situated between the later and earlier fields. The array's own cleanup
    sees exactly the completed prefix, independently of any pending child. -/
theorem memberArray_cleanup {m : Memory} {parent arr : Addr} {owner b : Block}
    {before after : List Member} {name : String} {off : Nat} {xs : Array Addr}
    (ho : m.blocks[parent.block]? = some (some owner))
    (hr : owner.elements = none)
    (hf : owner.fields = before ++ ⟨name, false, some arr, off⟩ :: after)
    (ha : m.blocks[arr.block]? = some (some b))
    (hp : b.elements = some xs) (hd : b.destructor = some "") :
    m.memberActions (.loc parent) =
      m.fieldActions after ++ ("", .loc arr) :: m.fieldActions before ∧
    m.memberActions (.loc arr) = m.elementActions xs := by
  simp [memberActions, ho, hr, hf, ha, hp, hd, fieldActions, List.filterMap_append, guard]

/-- During unwinding, later rows are visited before the interrupted row.
    Only completed elements of that row precede cleanup of earlier rows.
    Empty later rows have no element actions. -/
theorem row_cleanup {m : Memory} {outer row : Addr} {matrix inner : Block}
    {before after completed : Array Addr}
    (ho : m.blocks[outer.block]? = some (some matrix))
    (hs : matrix.elements = some (before.push row ++ after))
    (hr : m.blocks[row.block]? = some (some inner))
    (hd : inner.destructor = some "") (hp : inner.elements = some completed) :
    m.memberActions (.loc outer) =
      m.elementActions after ++ ("", .loc row) :: m.elementActions before ∧
    m.memberActions (.loc row) = m.elementActions completed := by
  simp [memberActions, ho, hs, hr, hd, hp, elementActions, List.filterMap_append]

/-- Finishing a record array embedded in another object transfers no
    responsibility to the current scope, even inside a temporary scope. -/
theorem finishMemberArray {m m' : Memory} {a : Addr} {b : Block} {v : Value}
    (ha : m.blocks[a.block]? = some (some b))
    (hb : b.storage = .member) (hc : b.phase = .constructing)
    (done : m.finishArray (.loc a) = .ok (m', v)) :
    v = .loc a ∧ m'.scopes = m.scopes ∧
    m'.blocks[a.block]? = some (some { b with phase := .live, scalarPrefix := none }) := by
  by_cases h : a.block = 0
  · simp [finishArray, Memory.building, storageAt, h] at done
    cases done
  have bound := (Array.getElem?_eq_some_iff.mp ha).choose
  have hl : m.storageAt a = .ok b := by simp [storageAt, h, ha]
  cases he : b.elements with
  | none =>
    have bad : m.building (.loc a) = .error (.unsupported "expected a record array") := by
      simp [Memory.building, hl, Bind.bind, Except.bind, he, hc]
      rfl
    rw [finishArray, bad] at done
    contradiction
  | some xs =>
    have good : m.building (.loc a) = .ok (a, b, false, xs) := by
      simp [Memory.building, hl, Bind.bind, Except.bind, hb, he, hc]
      rfl
    rw [finishArray, good] at done
    simp [Bind.bind, Except.bind, hb] at done
    split at done <;> cases done
    simp [bound, he, hb]

/-- Exception storage starts at a fresh block and belongs to no lexical
    scope, so popping an initiating handler cannot destroy it. -/
theorem newException_fresh {m m' : Memory} {ty : Ty} {v obj : Value}
    (h : m.newException ty v = .ok (m', obj)) :
    obj = .loc ⟨m.blocks.size, 0⟩ ∧ m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size + 1 := by
  unfold newException at h
  split at h <;> try contradiction
  all_goals
    simp [reserve] at h
    split at h <;> cases h <;> simp

/-- Fresh storage hides any previous declaration with this name. The
    declaration is already addressable, but neither a read nor an assignment
    to that same location can observe or start its lifetime. -/
theorem reserveLocal_spec {m m' : Memory} {x : Param} {a : Addr}
    (nonempty : 0 < m.blocks.size) (h : m.reserveLocal x = .ok (m', a)) (v : Value) :
    a = ⟨m.blocks.size, 0⟩ ∧ m'.blocks.size = m.blocks.size + 1 ∧
    m'.lookup x.id = .ok (.loc a) ∧ m'.phaseAt a.block = some .reserved ∧
    m'.address (.loc a) = .ok (.ptr a) ∧
    m'.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    m'.write (.loc a) v = .error (.ub "object outside its lifetime") := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [reserveLocal, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocal, reserve, limit, Memory.name, hs] at h
  · contradiction
  cases h
  simp [address, lookup, phaseAt, load, write, element, storageAt, Nat.ne_of_gt nonempty,
    accessFault, cellPhase, List.lookup_cons_self]
  exact ⟨rfl, rfl⟩

theorem reserveLocal_block {m mid : Memory} {x : Param} {a : Addr}
    (h : m.reserveLocal x = .ok (mid, a)) :
    ∃ b, mid.blocks[a.block]? = some (some b) ∧ b.size = 1 ∧
      b.scalarPrefix = none ∧ b.arraySite = none ∧ b.phase = .reserved := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [reserveLocal, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocal, reserve, limit, Memory.name, hs] at h
  · contradiction
  cases h
  simp

/-- Allocation preserves *all* old storage, including tombstones. -/
theorem reserveLocal_preserves {m m' : Memory} {x : Param} {a : Addr}
    (h : m.reserveLocal x = .ok (m', a)) {j : Nat} (old : j < m.blocks.size) :
    m'.blocks[j]? = m.blocks[j]? := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [reserveLocal, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocal, reserve, limit, Memory.name, hs] at h
  · contradiction
  cases h
  simp [Array.getElem?_push, old, Nat.ne_of_lt old]

/-- A local array receives fresh storage and a single lexical owner.
    Its initial prefix is empty and its name shadows earlier bindings. -/
theorem reserveLocalArray_spec {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    a = ⟨m.blocks.size, 0⟩ ∧
    mid.blocks = m.blocks.push (some {
      storage := .auto, phase := .constructing, scalarPrefix := some 0,
      size := n, ty := some t, fill := .uninit, cells := ∅ }) ∧
    ∃ s rest, m.scopes = s :: rest ∧
      mid.scopes = {s with names := (id, a) :: s.names, owned := a.block :: s.owned} :: rest := by
  by_cases limit : 4294967296 ≤ n ∨ 2147483648 ≤ m.blocks.size
  · simp [reserveLocalArray, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocalArray, reserve, limit, Memory.name, hs] at h
  · contradiction
  cases h
  exact ⟨rfl, rfl, _, _, rfl, rfl⟩

theorem reserveLocalArray_lookup {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    mid.lookup id = .ok (.loc a) := by
  obtain ⟨_, _, _, _, _, scopes⟩ := reserveLocalArray_spec h
  simp [lookup, scopes, List.lookup_cons_self]
  rfl

/-- [basic.scope.pdecl]/1, [basic.life]/1. The fresh array has a name
    but no initialized elements. All older storage stays intact. -/
theorem reserveLocalArray_before {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (nonempty : 0 < m.blocks.size) (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    mid.phaseAt a.block = some .constructing ∧
    (∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?) ∧
    ∀ i, i < n → ∀ v,
      mid.load (.loc ⟨a.block, i⟩) = .error (.ub "array element outside its lifetime") ∧
      mid.write (.loc ⟨a.block, i⟩) v = .error (.ub "array element outside its lifetime") := by
  obtain ⟨rfl, fresh, _⟩ := reserveLocalArray_spec h
  have nz := Nat.ne_of_gt nonempty
  have present := congrArg (fun bs => bs[m.blocks.size]?) fresh
  simp at present
  refine ⟨by simp [phaseAt, nz, present], ?_, ?_⟩
  · intro j old
    simp [fresh, Array.getElem?_push, old, Nat.ne_of_lt old]
  · intro i hi v
    exact scalar_before_lifetime (a := ⟨m.blocks.size, i⟩) nz present hi rfl (Nat.zero_le i) v

/-- Completing an automatic array requires its exact construction prefix,
    marks the whole array live and discharges the initialization authority. -/
theorem fillScalarTail_auto {m out : Memory} {a : Addr} {b : Block} {n : Nat} {v : Value}
    (present : m.blocks[a.block]? = some (some b)) (localArray : b.storage = .auto)
    (h : m.fillScalarTail a n v = .ok out) :
    b.phase = .constructing ∧ b.scalarPrefix = some n ∧ n ≤ b.size ∧
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size ∧
    (∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
    out.blocks[a.block]? = some (some { b with
      cells := b.cells.filter (fun i _ => i < n), fill := v, scalarPrefix := none, phase := .live }) ∧
    ∀ j w, out.fillScalarTail a j w = .error (.unsupported "invalid scalar array suffix") := by
  by_cases null : a.block = 0
  · simp [fillScalarTail, storageAt, null] at h
    contradiction
  have bound := (Array.getElem?_eq_some_iff.mp present).choose
  simp [fillScalarTail, storageAt, null, present, localArray, Bind.bind, Except.bind] at h
  split at h <;> cases h
  rename_i valid
  obtain ⟨⟨⟨⟨_, ⟨phase, progress⟩⟩, _⟩, _⟩, count⟩ := valid
  refine ⟨phase, progress, count, rfl, by simp, ?_, by simp [bound, localArray], ?_⟩
  · exact fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)
  · intro j w
    simp [fillScalarTail, storageAt, null, bound, Bind.bind, Except.bind]
    rfl

/-- [dcl.init]/7.2–3, [basic.indet]/1–2. Any element can receive its first
    value without reading the old contents. The write changes neither
    other elements nor allocation identities or lexical bindings. -/
structure IndeterminateArray (m : Memory) (a : Addr) (n : Nat) : Prop where
  read : ∀ i, i < n → m.load (.loc ⟨a.block, i⟩) = .error (.ub "read of indeterminate value")
  write : ∀ i, i < n → ∀ v, v ≠ .uninit → ∃ out,
    m.write (.loc ⟨a.block, i⟩) v = .ok out ∧ out.load (.loc ⟨a.block, i⟩) = .ok v ∧
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size ∧
    (∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∀ j, j < n → j ≠ i → out.load (.loc ⟨a.block, j⟩) = m.load (.loc ⟨a.block, j⟩)

theorem indeterminateArray_of_cells {m : Memory} {a : Addr} {b : Block}
    (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (live : b.phase = .live) (complete : b.scalarPrefix = none)
    (empty : ∀ i, i < b.size → b.cells.getD i b.fill = .uninit) :
    IndeterminateArray m a b.size := by
  constructor
  · intro i hi
    simp [load, element, storageAt, nz, present, hi, accessFault, cellPhase, live, complete, empty i hi]
  · intro i hi v det
    let out := {m with
      blocks := m.blocks.setIfInBounds a.block (some {b with cells := b.cells.insert i v})}
    have store : m.write (.loc ⟨a.block, i⟩) v = .ok out := by
      simp [write, element, storageAt, nz, present, hi, accessFault, cellPhase, live, complete, out]
    refine ⟨out, store, load_write store det, rfl, by simp [out], ?_, ?_⟩
    · exact fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)
    · intro j hj ne
      obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp present
      simp [out, load, element, storageAt, nz, bound, get, hj, accessFault, cellPhase,
        live, complete, Std.TreeMap.getD_insert, Ne.symm ne]

/-- A fresh local array can always complete default initialization.
    Completion uses a sparse fill, retains the new binding and touches
    no neighboring block. No premise assumes a successful fill. -/
theorem reserveLocalArray_default {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (nonempty : 0 < m.blocks.size) (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    ∃ out, mid.fillScalarTail a 0 .uninit = .ok out ∧ out.lookup id = .ok (.loc a) ∧
      out.phaseAt a.block = some .live ∧ out.scopes = mid.scopes ∧
      out.blocks.size = mid.blocks.size ∧
      (∀ j, j ≠ a.block → out.blocks[j]? = mid.blocks[j]?) ∧
      IndeterminateArray out a n := by
  obtain ⟨rfl, fresh, _⟩ := reserveLocalArray_spec h
  have nz := Nat.ne_of_gt nonempty
  have present := congrArg (fun bs => bs[m.blocks.size]?) fresh
  simp at present
  obtain ⟨out, done⟩ : ∃ out, mid.fillScalarTail ⟨m.blocks.size, 0⟩ 0 .uninit = .ok out := by
    simp [fillScalarTail, storageAt, nz, present, Bind.bind, Except.bind, Pure.pure, Except.pure]
  obtain ⟨_, _, _, scopes, size, other, after, _⟩ := fillScalarTail_auto present rfl done
  refine ⟨out, done, ?_, by simp [phaseAt, nz, after], scopes, size, other, ?_⟩
  · simpa [lookup, scopes] using reserveLocalArray_lookup h
  · exact indeterminateArray_of_cells nz after rfl rfl (by
      intro i _
      simp [Std.TreeMap.getD_filter])

/-- [basic.life]/1. Both explicit and vacuous initialization start the
    lifetime and preserve the frame. Only the former supplies a value. -/
theorem initScalar_effect {m m' : Memory} {a : Addr} {v : Value}
    (h : m.initScalar a v = .ok m') :
    m.phaseAt a.block = some .reserved ∧ m'.phaseAt a.block = some .live ∧
    m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size ∧
    m'.address (.loc a) = m.address (.loc a) ∧
    m'.load (.loc a) = (match (generalizing := false) v with
      | .uninit => .error (.ub "read of indeterminate value")
      | x => .ok x) ∧
    (∀ w, m'.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
    ∀ j, j ≠ a.block → m'.blocks[j]? = m.blocks[j]? := by
  by_cases hz : a.block = 0
  · simp [initScalar, element, storageAt, hz, Bind.bind, Except.bind] at h
  cases hb : m.blocks[a.block]? with
  | none => simp [initScalar, element, storageAt, hz, hb, Bind.bind, Except.bind] at h
  | some entry =>
    cases entry with
    | none => simp [initScalar, element, storageAt, hz, hb, Bind.bind, Except.bind] at h
    | some b =>
      obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
      by_cases within : a.index < b.size
      · simp [initScalar, element, storageAt, hz, hb, within, Bind.bind, Except.bind] at h
        split at h <;> try contradiction
        rename_i ready
        cases h
        simp [phaseAt, address, initScalar, load, element, storageAt, accessFault, cellPhase,
          hz, get, bound, ready, Bind.bind, Except.bind, Std.TreeMap.getD_insert_self]
        exact ⟨rfl, fun _ => rfl, fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩
      · simp [initScalar, element, storageAt, hz, hb, within, Bind.bind, Except.bind] at h

/-- A successful scalar initialization preserves names, ownership and
    address identity. It changes only the targeted cell and cannot repeat. -/
theorem initScalar_spec {m m' : Memory} {a : Addr} {v : Value}
    (h : m.initScalar a v = .ok m') (determinate : v ≠ .uninit) :
    m.phaseAt a.block = some .reserved ∧ m'.phaseAt a.block = some .live ∧
    m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size ∧
    m'.address (.loc a) = m.address (.loc a) ∧ m'.load (.loc a) = .ok v ∧
    (∀ w, m'.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
    ∀ j, j ≠ a.block → m'.blocks[j]? = m.blocks[j]? := by
  cases v <;> first | exact initScalar_effect h | contradiction

/-- [dcl.init]/7.3, [basic.indet]/1–2. A default-initialized scalar is
    live and addressable. Reading its indeterminate value is a distinct
    fault from accessing storage outside the object's lifetime. -/
theorem initScalar_uninit {m m' : Memory} {a : Addr}
    (h : m.initScalar a .uninit = .ok m') :
    m.phaseAt a.block = some .reserved ∧ m'.phaseAt a.block = some .live ∧
    m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size ∧
    m'.address (.loc a) = m.address (.loc a) ∧
    m'.load (.loc a) = .error (.ub "read of indeterminate value") ∧
    (∀ w, m'.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
    ∀ j, j ≠ a.block → m'.blocks[j]? = m.blocks[j]? :=
  initScalar_effect h

/-- An ordinary write to a complete live scalar does not read the old
    contents. This includes the first store after vacuous initialization. -/
theorem writeScalar_ready {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (direct : b.arraySite = none) (live : b.phase = .live) (v : Value) :
    let out := {m with
      blocks := m.blocks.setIfInBounds a.block (some {b with cells := b.cells.insert 0 v})}
    m.write (.loc a) v = .ok out ∧ out.address (.loc a) = .ok (.ptr a) := by
  obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
  simp [write, address, element, storageAt, accessFault, cellPhase, get, nz, start, size,
    single, direct, live, bound, Bind.bind, Except.bind]
  rfl

/-- The gap before initialization, including a reuse interval, permits
    address formation but no load or store of this scalar. -/
theorem inactive_scalar {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (direct : b.arraySite = none) (inactive : b.phase ≠ .live) (v : Value) :
    m.address (.loc a) = .ok (.ptr a) ∧
    m.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    m.write (.loc a) v = .error (.ub "object outside its lifetime") := by
  simp [address, load, write, element, storageAt, accessFault, cellPhase, hb, nz, start,
    size, single, direct, inactive, Bind.bind, Except.bind]
  rfl

/-- The initialized object keeps the exact slot and generation selected
    at reservation. No new allocation or second generation is needed. -/
theorem initScalar_ready {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (ready : b.phase = .reserved) (v : Value) :
    ∃ out, m.initScalar a v = .ok out ∧
      out.blocks[a.block]? = some (some {b with phase := .live, cells := b.cells.insert 0 v}) := by
  obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
  simp [initScalar, element, storageAt, get, nz, start, size, single, ready,
    Bind.bind, Except.bind, pure, Except.pure, bound]

/-- A destructor starts exactly once. Class lifetime ends at this boundary,
    while the storage, fields and ownership remain available to its body. -/
theorem beginDestruction_spec {m m' : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b))
    (h : m.beginDestruction (.loc a) = .ok m') :
    b.phase = .live ∧ m'.phaseAt a.block = some .destroying ∧ m'.scopes = m.scopes ∧
    m'.blocks[a.block]? = some (some { b with phase := .destroying }) ∧
    m'.beginDestruction (.loc a) = .error (.ub "destructor already running") := by
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases hz : a.block = 0
  · simp [beginDestruction, storageAt, hz, Bind.bind, Except.bind] at h
  simp [beginDestruction, storageAt, hz, hb, Bind.bind, Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i live
  have live' : b.phase = .live := by cases hp : b.phase <;> rw [hp] at live <;> first | contradiction | rfl
  cases h
  simp_all [beginDestruction, phaseAt, storageAt, Bind.bind, Except.bind]
  rfl

/-- The register continuation publishes the completed class at its original
    address. Earlier completions follow it, even when they were allocated later. -/
theorem registration_spec {m : Memory} {a : Addr} {b : Block} {s : Scope} {ss : List Scope}
    (hs : m.scopes = s :: ss) (hb : m.blocks[a.block]? = some (some b))
    (hc : b.phase = .constructing) (nz : a.block ≠ 0) (first : a.index = 0) (d : String) :
    let out := m.onExit d (.loc a)
    out.phaseAt a.block = some .live ∧
    out.blocks[a.block]? = some (some { b with phase := .live, scalarPrefix := none }) ∧
    out.actions.head? = some (d, .loc a) := by
  obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
  cases a with
  | mk block index =>
    change index = 0 at first
    subst index
    have yes : (Phase.constructing == Phase.constructing) = true := rfl
    have self : (Value.loc ⟨block, 0⟩ == Value.loc ⟨block, 0⟩) = true := by
      change (block == block && (0 : Nat) == 0) = true
      simp
    simp [onExit, hs, markLive, phaseAt, nz, actions, schedule, bound, get, hc,
      yes, show (Phase.live != Phase.ended) = true from rfl, interleaveExits, self]

private theorem clear_preserves_tombstone {bs : Array (Option Block)} {dead : Nat}
    (id : Nat) (h : bs[dead]? = some none) :
    (bs.setIfInBounds id none)[dead]? = some none := by
  by_cases eq : id = dead
  · subst id
    obtain ⟨within, _⟩ := Array.getElem?_eq_some_iff.mp h
    simp [within]
  · rw [Array.getElem?_setIfInBounds_ne eq, h]

/-- Retirement first clears its own slot and then visits the owned subobjects.
    A descendant cannot revive a slot, even in a cyclic ownership graph. -/
private theorem retire_clears (fuel : Nat) (bs : Array (Option Block)) (id dead : Nat)
    (h : bs[dead]? = some none ∨ (0 < fuel ∧ id = dead ∧ dead < bs.size)) :
    (retire fuel bs id)[dead]? = some none := by
  induction fuel generalizing bs id with
  | zero => simpa [retire] using h
  | succ fuel ih =>
    rw [retire]
    cases he : bs[id]? with
    | none =>
      rcases h with h | ⟨_, rfl, within⟩
      · exact h
      · simp [within] at he
    | some entry =>
      cases entry with
      | none =>
        rcases h with h | ⟨_, rfl, _⟩
        · exact h
        · exact he
      | some b =>
        have cleared : (bs.setIfInBounds id none)[dead]? = some none := by
          rcases h with h | ⟨_, rfl, within⟩
          · exact clear_preserves_tombstone id h
          · simp [within]
        refine List.foldlRecOn (motive := fun xs : Array (Option Block) =>
          xs[dead]? = some none) b.fields _ ?_ ?_
        · refine Array.foldl_induction (fun _ xs : _ => xs[dead]? = some none) ?_ ?_
          · cases b.whole with
            | none => exact cleared
            | some a => exact clear_preserves_tombstone a.block cleared
          · intro i xs hx
            exact ih xs _ (.inl hx)
        · intro xs hx f _
          cases f.binding with
          | none => exact hx
          | some a =>
            by_cases ref : f.isRef
            · simpa [ref] using hx
            · simpa [ref] using ih xs a.block (.inl hx)

theorem retire_preserves_tombstone (fuel : Nat) (bs : Array (Option Block))
    (id dead : Nat) (h : bs[dead]? = some none) :
    (retire fuel bs id)[dead]? = some none :=
  retire_clears fuel bs id dead (.inl h)

/-- Finishing destruction of another object cannot reopen an expired block. -/
theorem endRecord_preserves_tombstone (m : Memory) (obj : Value) (dead : Nat)
    (h : m.blocks[dead]? = some none) :
    (m.endRecord obj).blocks[dead]? = some none := by
  cases obj <;> try exact h
  case loc a => exact retire_preserves_tombstone m.blocks.size m.blocks a.block dead h

/-- Ending an allocated record marks the block as ended, including when
    an earlier cleanup has already retired the same block. -/
theorem endRecord_tombstone (m : Memory) (a : Addr) (within : a.block < m.blocks.size) :
    (m.endRecord (.loc a)).blocks[a.block]? = some none :=
  retire_clears m.blocks.size m.blocks a.block a.block
    (.inr ⟨Nat.zero_lt_of_lt within, rfl, within⟩)

theorem endRecord_ended (m : Memory) (a : Addr) (nonnull : a.block ≠ 0)
    (within : a.block < m.blocks.size) :
    (m.endRecord (.loc a)).phaseAt a.block = some .ended := by
  simp [phaseAt, nonnull, endRecord_tombstone m a within]

/-- Finishing an embedded object retains its block and its previous
    address. All cells, including a previously live array prefix, now
    reject value access. All other storage identities are unchanged. -/
theorem finish_member_spec {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (hm : b.storage = .member)
    (nz : a.block ≠ 0) (v : Value) :
    let out := m.finishDestruction (.loc a)
    out.phaseAt a.block = some .ended ∧
    out.blocks[a.block]? = some (some {b with phase := .ended, destructor := none, scalarPrefix := none}) ∧
    (∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∀ i, i < b.size →
      out.address (.loc ⟨a.block, i⟩) = .ok (.ptr (b.arraySite.getD ⟨a.block, i⟩)) ∧
      out.load (.loc ⟨a.block, i⟩) = .error (.ub "object outside its lifetime") ∧
      out.write (.loc ⟨a.block, i⟩) v = .error (.ub "object outside its lifetime") := by
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  dsimp only
  simp only [finishDestruction, hb, ite_eq_left hm]
  refine ⟨by simp [phaseAt, nz, bound], by simp [bound], ?_, ?_⟩
  · exact fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)
  · intro i hi
    simp [address, load, write, accessFault, cellPhase, element, storageAt,
      nz, bound, hi, Bind.bind, Except.bind]
    rfl

/-- An ended record cannot be a member access receiver or a new
    destruction target, even when its storage is still allocated. -/
theorem ended_inaccessible {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (he : b.phase = .ended)
    (nz : a.block ≠ 0) (first : a.index = 0) (within : 0 < b.size) (id : String) :
    m.member (.loc a) id = .error (.ub "object outside its lifetime") ∧
    m.beginDestruction (.loc a) = .error (.ub "destruction outside its lifetime") := by
  simp [member, recordAt, beginDestruction, element, storageAt, hb, he, nz, first,
    within, Bind.bind, Except.bind]
  exact ⟨rfl, rfl⟩

/-- In the gap before a replacement constructor begins, an address can
    still designate storage. It cannot select members or begin destruction. -/
theorem reserved_inaccessible {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (he : b.phase = .reserved)
    (nz : a.block ≠ 0) (first : a.index = 0) (within : 0 < b.size) (id : String) :
    m.member (.loc a) id = .error (.ub "object outside its lifetime") ∧
    m.beginDestruction (.loc a) = .error (.ub "destruction outside its lifetime") := by
  simp [member, recordAt, beginDestruction, element, storageAt, hb, he, nz, first,
    within, Bind.bind, Except.bind]
  exact ⟨rfl, rfl⟩

/-- Finishing the complete owner releases its own address as well.
    A later designation cannot succeed via retained storage. -/
theorem finish_owner_released {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (hm : b.storage ≠ .member)
    (nz : a.block ≠ 0) :
    let out := m.finishDestruction (.loc a)
    out.blocks[a.block]? = some none ∧
    out.deref (.ptr a) = .error (.ub "object outside its lifetime") := by
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  have gone := m.endRecord_tombstone a bound
  simp [finishDestruction, hb, hm, gone, deref, element, storageAt, nz, Bind.bind, Except.bind]

/-- [expr.new]/23. Reservation appends one fresh block with an empty live
    prefix. Only the current scope acquires ownership, without any exit
    action, so even a zero bound needs no element or destructor traversal. -/
theorem reserveScalarArray_spec {m m' : Memory} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveScalarArray t n = .ok (m', a)) :
    a = ⟨m.blocks.size, 0⟩ ∧
    m'.blocks = m.blocks.push (some {
      storage := .dynamic true, phase := .constructing, scalarPrefix := some 0,
      size := n, ty := some t, fill := .uninit, cells := ∅ }) ∧
    ∃ s rest, m.scopes = s :: rest ∧
      m'.scopes = { s with owned := a.block :: s.owned } :: rest := by
  by_cases allowed : scalarElement t = true
  · cases hs : m.scopes <;> simp [reserveScalarArray, allowed, hs, reserve] at h
    split at h <;> cases h
    exact ⟨rfl, rfl, _, _, rfl, rfl⟩
  · simp [reserveScalarArray, allowed] at h
    contradiction

/-- The array bound exception has its own identity, outside lexical
    ownership. The handler releases that identity on its final exit. -/
theorem newLengthException_fresh {m m' : Memory} {obj : Value}
    (h : m.newLengthException = .ok (m', obj)) :
    obj = .loc ⟨m.blocks.size, 0⟩ ∧ m'.scopes = m.scopes ∧
    m'.blocks = m.blocks.push (some {
      storage := .exception, ty := some lengthExceptionTy, size := 1,
      fill := .uninit, cells := ∅ }) ∧
    (m'.endException obj).blocks[m.blocks.size]? = some none := by
  simp [newLengthException, reserve] at h
  split at h <;> cases h
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [endException, expire]
  apply retire_clears
  exact .inr ⟨by simp, rfl, by simp⟩

/-- Only the exact completed prefix can be extended by the sparse
    suffix update. The operation keeps the same dynamic storage and
    rollback obligation while marking every remaining cell live. -/
theorem fillScalarTail_dynamic {m m' : Memory} {a : Addr} {b : Block} {n : Nat} {v : Value}
    (present : m.blocks[a.block]? = some (some b)) (dyn : b.storage = .dynamic true)
    (h : m.fillScalarTail a n v = .ok m') :
    b.phase = .constructing ∧ b.scalarPrefix = some n ∧ n ≤ b.size ∧
    m'.scopes = m.scopes ∧ m'.blocks[a.block]? = some (some { b with
      cells := b.cells.filter (fun i _ => i < n), fill := v, scalarPrefix := none, phase := .live }) := by
  by_cases null : a.block = 0
  · simp [fillScalarTail, storageAt, null] at h
    contradiction
  have bound := (Array.getElem?_eq_some_iff.mp present).choose
  simp [fillScalarTail, storageAt, null, present, dyn, Bind.bind, Except.bind] at h
  split at h <;> cases h
  rename_i valid
  obtain ⟨⟨⟨⟨_, ⟨⟨⟨constructing, progress⟩, _⟩, _⟩⟩, _⟩, _⟩, count⟩ := valid
  exact ⟨constructing, progress, count, rfl, by simp [bound, dyn]⟩

/-- The successful new-expression transfers no cells. Its live, deletable
    allocation is detached from the current scope's rollback list. -/
theorem releaseScalarArray_spec {m m' : Memory} {a : Addr}
    (h : m.releaseScalarArray a = .ok m') :
    m'.blocks = m.blocks ∧ m'.phaseAt a.block = some .live ∧
    m'.deletingArray (.ptr a) = .ok none ∧
    ∃ s rest, m.scopes = s :: rest ∧ a.block ∈ s.owned ∧
      m'.scopes = { s with owned := s.owned.filter (· != a.block) } :: rest := by
  by_cases null : a.block = 0
  · simp [releaseScalarArray, storageAt, null] at h
    contradiction
  cases present : m.blocks[a.block]? with
  | none => simp [releaseScalarArray, storageAt, null, present] at h; contradiction
  | some slot =>
    cases slot with
    | none => simp [releaseScalarArray, storageAt, null, present] at h; contradiction
    | some b =>
      cases hs : m.scopes <;>
        simp [releaseScalarArray, storageAt, null, present, hs, Bind.bind, Except.bind] at h
      · split at h <;> contradiction
      split at h <;> try contradiction
      split at h <;> cases h
      rename_i s rest valid owns
      obtain ⟨⟨⟨⟨⟨⟨⟨first, dyn⟩, live⟩, _⟩, _⟩, scalar⟩, _⟩, _⟩ := valid
      have phase : b.phase = .live := by
        cases hp : b.phase <;> simp [hp] at live ⊢ <;> contradiction
      have kind : b.storage = .dynamic true := by
        cases hk : b.storage <;> simp [hk] at dyn ⊢ <;> try contradiction
        cases ‹Bool› <;> cases dyn
        rfl
      refine ⟨rfl, by simp [phaseAt, null, present, phase], ?_, _, _, rfl, owns, rfl⟩
      have nz : (a == Addr.null) = false := by
        change (a.block == 0 && a.index == 0) = false
        simp [null]
      simp [deletingArray, Memory.deleteTarget, storageAt, null, present, phase, kind, first, nz,
        show (Phase.live == Phase.destroying) = false from rfl,
        show (Phase.live != Phase.live) = false from rfl,
        show (Storage.dynamic true != Storage.dynamic true) = false from rfl,
        Bind.bind, Except.bind, Pure.pure, Except.pure, scalar]

/-- A cleanup may follow an alias to a different owner. At any other
    allocated slot its only possible effect is to leave a tombstone. -/
private theorem retire_frame (fuel : Nat) (bs : Array (Option Block)) (id j : Nat)
    (b : Block) (h : bs[j]? = some (some b) ∨ bs[j]? = some none) :
    (retire fuel bs id)[j]? = some (some b) ∨ (retire fuel bs id)[j]? = some none := by
  let P := fun xs : Array (Option Block) => xs[j]? = some (some b) ∨ xs[j]? = some none
  have clear (xs : Array (Option Block)) (i : Nat) (hx : P xs) : P (xs.setIfInBounds i none) := by
    by_cases eq : i = j
    · subst i
      have within : j < xs.size := by
        rcases hx with hx | hx <;> exact (Array.getElem?_eq_some_iff.mp hx).choose
      exact .inr (by simp [within])
    · unfold P
      rw [Array.getElem?_setIfInBounds_ne eq]
      exact hx
  induction fuel generalizing bs id with
  | zero => exact h
  | succ fuel ih =>
    rw [retire]
    split
    · exact h
    · exact h
    · rename_i owner _
      refine List.foldlRecOn (motive := P) owner.fields _ ?_ ?_
      · refine Array.foldl_induction (fun _ xs => P xs) ?_ ?_
        · cases owner.whole with
          | none => exact clear bs id h
          | some a => exact clear _ a.block (clear bs id h)
        · intro i xs hx
          exact ih xs _ hx
      · intro xs hx f _
        cases f.binding with
        | none => exact hx
        | some a =>
          by_cases ref : f.isRef
          · simpa [ref] using hx
          · simpa [ref] using ih xs a.block hx

/-- [expr.new]/25. Exiting with a provisional dynamic array always
    retires it, even when newer temporaries precede it in the scope.
    No assumption about the number of initialized elements is needed. -/
theorem leave_dynamic_array {m : Memory} {s : Scope} {rest : List Scope} {id : Nat} {b : Block}
    (hs : m.scopes = s :: rest) (owner : id ∈ s.owned)
    (present : m.blocks[id]? = some (some b)) (dyn : b.storage = .dynamic true) :
    m.leave.blocks[id]? = some none := by
  let step (mem : Memory) (i : Nat) :=
    match mem.blocks[i]? with
    | some (some {storage := .member, ..}) => mem
    | _ => mem.expire i
  let dead := fun mem : Memory => mem.blocks[id]? = some none
  have stays (mem : Memory) (i : Nat) (h : dead mem) : dead (step mem i) := by
    unfold step
    split
    · exact h
    · exact retire_preserves_tombstone _ _ _ _ h
  suffices ∀ ids : List Nat, ∀ mem : Memory,
      (mem.blocks[id]? = some (some b) ∧ id ∈ ids) ∨ dead mem →
      dead (ids.foldl step mem) by
    rw [leave, hs]
    exact this s.owned {m with scopes := rest} (.inl ⟨present, owner⟩)
  intro ids
  induction ids with
  | nil =>
    intro mem h
    simpa using h
  | cons i ids ih =>
    intro mem h
    apply ih
    rcases h with ⟨alive, owns⟩ | past
    · rcases List.mem_cons.mp owns with rfl | later
      · right
        have bound := (Array.getElem?_eq_some_iff.mp alive).choose
        have same : step mem id = mem.expire id := by
          unfold step
          rw [alive]
          split
          · rename_i bad
            cases bad
            contradiction
          · rfl
        rw [same]
        exact retire_clears _ _ _ _ (.inr ⟨Nat.zero_lt_of_lt bound, rfl, bound⟩)
      · unfold step
        split
        · exact .inl ⟨alive, later⟩
        · rcases retire_frame mem.blocks.size mem.blocks i id b (.inl alive) with now | gone
          · exact .inl ⟨now, later⟩
          · exact .inr gone
    · exact .inr (stays mem i past)

/-- In particular, throwing in the very first initializer releases even
    an array whose elements have never started their lifetimes. -/
theorem reserveScalarArray_rollback {m m' : Memory} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveScalarArray t n = .ok (m', a)) :
    m'.leave.blocks[a.block]? = some none := by
  obtain ⟨rfl, appended, s, rest, _, scopes⟩ := reserveScalarArray_spec h
  have fresh := congrArg (fun bs => bs[m.blocks.size]?) appended
  simp at fresh
  exact leave_dynamic_array scopes List.mem_cons_self fresh rfl

end Theseus.Memory
