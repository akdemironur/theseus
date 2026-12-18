import Theseus.RollbackTrace

/-! Fresh direct record storage. The static layout test uses no memory or code.
A reservation produces one fresh contiguous interval of immediate member
identities, even when later constructions allocate at arbitrary depths. -/

namespace Theseus.Lifetime
open Memory

def field (n : String) : Param := ⟨n, .record n, false⟩

def ordinary (n : String) : Bool := !(n.startsWith "base:" || n.startsWith "virtual:")

def layoutOK (records : List Record) (names : List String) : Bool :=
  match layout records (records.length + 1) (names.map field) with
  | .error _ => false
  | .ok shape => shape.slots.length == names.length

def slot (n : String) (i off : Nat) : Member := ⟨n, false, some ⟨i,0⟩, off⟩

def freshBlock (a : Addr) (n : String) (off : Nat) : Block :=
  { storage := .member, ty := some (.record n), size := 1, fill := .uninit
    cells := Std.TreeMap.ofList ([] : List (Nat × Value)), position := some (a.block, off), phase := .reserved }

inductive Slots (m : Memory) (a : Addr) : Nat → List String → List Member → Prop where
  | nil : Slots m a i [] []
  | cons : m.blocks[i]? = some (some (freshBlock a n off)) →
      Slots m a (i+1) ns fs → Slots m a i (n::ns) (slot n i off :: fs)

variable {m out : Memory} {a : Addr} {b c : Block} {s : Scope} {ss : List Scope}
    {n d : String} {i off : Nat} {ns : List String} {fs : List Member}

theorem Slots.names (h : Slots m a i ns fs) : fs.map Member.id = ns := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem Slots.frame (h : Slots m a i ns fs)
    (same : ∀ j, i ≤ j → j < i + ns.length → out.blocks[j]? = m.blocks[j]?) :
    Slots out a i ns fs := by
  induction h with
  | nil => exact .nil
  | cons hb _ ih =>
    simp only [List.length_cons] at same
    exact .cons ((same _ (Nat.le_refl _) (by omega)).trans hb)
      (ih fun j le lt => same j (by omega) (by omega))

/-- A finite chain of positioned blocks, rooted at complete storage.
Each step towards the root strictly decreases the allocation number. -/
inductive Chain (m : Memory) : Nat → Prop where
  | root {i : Nat} {b : Block} : m.blocks[i]? = some (some b) → b.position = none → Chain m i
  | child {i j off : Nat} {b : Block} : m.blocks[i]? = some (some b) → b.position = some (j, off) →
      j < i → Chain m j → Chain m i

theorem Chain.frame (h : Chain m i) (same : ∀ j, j ≤ i → out.blocks[j]? = m.blocks[j]?) :
    Chain out i := by
  induction h with
  | root present pos => exact .root ((same _ (Nat.le_refl _)).trans present) pos
  | child present pos lt _ ih =>
    exact .child ((same _ (Nat.le_refl _)).trans present) pos lt
      (ih fun j le => same j (by omega))

theorem Chain.update (h : Chain m i) (old : m.blocks[i]? = some (some b))
    (now : out.blocks[i]? = some (some c)) (pos : c.position = b.position)
    (same : ∀ j, j < i → out.blocks[j]? = m.blocks[j]?) : Chain out i := by
  cases h with
  | root hb root =>
    rw [old] at hb
    cases hb
    exact .root now (pos.trans root)
  | child hb loc lt chain =>
    rw [old] at hb
    cases hb
    exact .child now (pos.trans loc) lt (chain.frame fun j le => same j (by omega))

theorem Chain.position {fuel : Nat} (h : Chain m i) (bound : i < fuel) :
    ∃ root dist, m.rootPosition fuel i = some (root, dist) ∧ root ≤ i := by
  induction h generalizing fuel with
  | root present pos =>
    cases fuel with
    | zero => omega
    | succ fuel => exact ⟨_, 0, by simp [rootPosition, present, pos], Nat.le_refl _⟩
  | @child i j off _ present pos lt _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨root, dist, eq, le⟩ := ih (fuel := fuel) (by omega)
      refine ⟨root, dist + off, ?_, by omega⟩
      simp [rootPosition, present, pos, eq]

theorem find_slot {prior tail : List Member} (fields : b.fields = prior ++ slot n i off :: tail)
    (unique : (b.fields.map Member.id).Nodup) :
    b.fields.find? (·.id == n) = some (slot n i off) := by
  rw [fields, List.map_append, List.map_cons] at unique
  have empty : prior.find? (·.id == n) = none := by
    apply List.find?_eq_none.mpr
    intro f mem eq
    exact (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mem)
      _ (.head _) (beq_iff_eq.mp eq)
  simp [fields, List.find?_append, empty, slot]

theorem select_slot (present : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (ix : a.index = 0) (size : b.size = 1) (phase : b.phase = .constructing)
    (single : b.elements = none) (found : b.fields.find? (·.id == n) = some (slot n i off)) :
    m.member (.loc a) n = .ok (.loc ⟨i,0⟩) := by
  simp [member, recordAt, element, storageAt, nz, present, ix, size, phase, single,
    show (Phase.constructing == Phase.reserved) = false by rfl,
    show (Phase.constructing == Phase.ended) = false by rfl, found, slot, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem adopt_slot (present : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (ix : a.index = 0) (size : b.size = 1) (chain : Chain m a.block)
    (found : b.fields.find? (·.id == n) = some (slot n i off)) (plain : ordinary n = true)
    (later : a.block < i) (child : m.blocks[i]? = some (some c)) (len : c.size = 1)
    (live : c.phase = .live) (fresh : c.destructor = none) (kind : c.storage = .member)
    (ty : c.ty = some (.record n)) (pos : c.position = some (a.block,off))
    (root : c.derivedRoot = none)
    (scopes : m.scopes = {s with owned := i :: s.owned, exits := [(d,.loc ⟨i,0⟩)]} :: ss)
    (noexit : s.exits = []) :
    m.initField (.loc a) (field n) (.loc ⟨i,0⟩) =
      .ok {m with blocks := m.blocks.setIfInBounds i (some {c with destructor := some d}),
                  scopes := s :: ss} := by
  obtain ⟨r, dist, path, le⟩ := chain.position (Array.getElem?_eq_some_iff.mp present).choose
  have nonzero : i ≠ 0 := by omega
  have distinct : i ≠ r := by omega
  have base : isBaseSlot ⟨n, .record n, false⟩ = false := by
    change (!(isBaseSlot ⟨n, .record n, false⟩)) = true at plain
    simpa using plain
  have addr : ((Addr.mk i 0) == (Addr.mk i 0)) = true := by
    change (i == i && (0 : Nat) == 0) = true
    simp
  have loc : (Value.loc ⟨i,0⟩ == Value.loc ⟨i,0⟩) = true := by
    change (i == i && (0 : Nat) == 0) = true
    simp
  have record : (Ty.record n == Ty.record n) = true := by
    change (n == n) = true
    simp
  have restore : {s with exits := []} = s := by rw [← noexit]
  simp [initField, field, adopt, element, storageAt, nz, nonzero, present, ix, size, child, len,
    found, slot, live, fresh, path, distinct, kind, ty, pos, root, scopes, detach,
    base, addr, loc, record, restore, bne,
    show ((none : Option Addr) == none) = true by rfl, show (Phase.live == Phase.live) = true by rfl,
    show (Storage.member == Storage.member) = true by rfl,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The allocator's fold specialized to first-time member construction.
This is definitionally the function in `Memory.record` at the given site. -/
private def reserveOne (a : Addr) :
    Memory × List Member → Param × Nat × Nat → Except Fault (Memory × List Member) :=
  fun (mem, slots) (f, start, bytes) => do
    if f.isRef then return (mem, ⟨f.id, true, none, start⟩ :: slots)
    let (mem, child) ← mem.reserveMember f.ty (a.block, start) bytes false
    let mem ← if isBaseSlot f then do
      let base ← mem.element child
      let base := { base with derivedRoot := some a }
      pure { mem with blocks := mem.blocks.setIfInBounds child.block (some base) }
    else pure mem
    return (mem, ⟨f.id, false, some child, start⟩ :: slots)

private theorem reserveOne_field (plain : ordinary n = true) (room : m.blocks.size < 2^31)
    (a : Addr) (off bytes : Nat) (acc : List Member) :
    reserveOne a (m, acc) (field n, off, bytes) =
      .ok ({m with blocks := m.blocks.push (some (freshBlock a n off))},
        slot n m.blocks.size off :: acc) := by
  have base : isBaseSlot ⟨n, .record n, false⟩ = false := by
    change (!(isBaseSlot ⟨n, .record n, false⟩)) = true at plain
    simpa using plain
  have limit : ¬2147483648 ≤ m.blocks.size := Nat.not_le.mpr room
  simp [reserveOne, field, base, reserveMember, reserve, limit, freshBlock, slot,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem reserve_slots (a : Addr) {offsets : List (Nat × Nat)}
    (len : offsets.length = ns.length)
    (plain : ∀ n ∈ ns, ordinary n = true)
    (room : m.blocks.size + ns.length ≤ 2^31) (acc : List Member) :
    ∃ next fs,
      ((ns.map field).zip offsets).foldlM (reserveOne a) (m,acc) =
        .ok (next, fs.reverse ++ acc) ∧
      next.blocks.size = m.blocks.size + ns.length ∧
      Slots next a m.blocks.size ns fs ∧
      ∀ j, j < m.blocks.size → next.blocks[j]? = m.blocks[j]? := by
  induction ns generalizing m offsets acc with
  | nil =>
    simp at len
    subst offsets
    exact ⟨m, [], rfl, rfl, .nil, fun _ _ => rfl⟩
  | cons n ns ih =>
    cases offsets with
    | nil => contradiction
    | cons entry entries =>
      obtain ⟨off,bytes⟩ := entry
      let mid := {m with blocks := m.blocks.push (some (freshBlock a n off))}
      have length : mid.blocks.size = m.blocks.size + 1 := by simp [mid]
      simp only [List.length_cons, Nat.succ.injEq] at len room
      obtain ⟨next, fs, folded, total, slots, keep⟩ := ih (m := mid) len
        (fun f mem => plain f (.tail _ mem)) (by omega) (slot n m.blocks.size off :: acc)
      refine ⟨next, slot n m.blocks.size off :: fs, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons,
          reserveOne_field (plain n (.head _)) (m := m) (by omega),
          List.reverse_cons, List.append_assoc, List.singleton_append]
        exact folded
      · simp only [List.length_cons]
        omega
      · rw [length] at slots
        exact .cons ((keep _ (by omega)).trans (by simp [mid])) slots
      · intro j lt
        rw [keep j (by omega)]
        simp [mid, Array.getElem?_push, Nat.ne_of_lt lt]

theorem begin_fresh {name : String} {names : List String} {records : List Record}
    (present : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0) (ix : a.index = 0)
    (size : b.size = 1) (gen : b.generation = 0) (ty : b.ty = some (.record name))
    (phase : b.phase = .reserved) (scopes : m.scopes = s :: ss)
    (owned : b.storage = .member ∨ (b.storage = .auto ∧ a.block ∈ s.owned))
    (plain : ∀ n ∈ names, ordinary n = true) (layout : layoutOK records names = true)
    (room : m.blocks.size + names.length ≤ 2^31) :
    ∃ out fs bytes,
      m.beginRecord (names.map field) (some (.record name)) records none none false (some a) =
        .ok (out, .loc a) ∧
      out.blocks.size = m.blocks.size + names.length ∧
      out.scopes = (if b.storage = .auto then s else {s with owned := a.block :: s.owned}) :: ss ∧
      out.blocks[a.block]? = some (some {b with
        phase := .constructing, fields := fs,
        recordBytes := bytes, derivedRoot := none, zeroed := false}) ∧
      Slots out a m.blocks.size names fs ∧
      ∀ j, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]? := by
  cases shape : Memory.layout records (records.length + 1) (names.map field) with
  | error fault => simp [layoutOK, shape] at layout
  | ok shapeInfo =>
    simp [layoutOK, shape] at layout
    obtain ⟨next, fs, folded, total, slots, keep⟩ := reserve_slots a layout plain room []
    let owner := {b with
      phase := .constructing, fields := fs,
      recordBytes := shapeInfo.size, derivedRoot := none, zeroed := false}
    let top := if b.storage = .auto then s else {s with owned := a.block :: s.owned}
    let out := { blocks := next.blocks.setIfInBounds a.block (some owner), scopes := top :: ss : Memory }
    have before := (Array.getElem?_eq_some_iff.mp present).choose
    have after : a.block < next.blocks.size := by omega
    refine ⟨out, fs, shapeInfo.size, ?_, by simp [out, total], rfl, by simp [out, after, owner], ?_, ?_⟩
    · have claim : (b.storage == .member || s.owned.contains a.block) = true := by
        rcases owned with eq | ⟨_,mem⟩
        · rw [eq]; rfl
        · simp [mem]
      have auto : (b.storage == .auto) = true ↔ b.storage = .auto := by
        cases b.storage <;> decide +revert
      have cmp : (Ty.record name == Ty.record name) = true := by change (name == name) = true; simp
      have first : m.retainedMember? (some a) = none := by
        simp [retainedMember?, present, gen]
      have storage : m.storageAt a = .ok b := by simp [storageAt, nz, present]
      have elem : m.element a = .ok b := by simp [element, storage, ix, size]
      have valid : (a.index == 0 && b.phase == .reserved && b.ty == some (.record name) &&
          (b.storage == .member || s.owned.contains a.block)) = true := by
        simpa [phase, ty, ix, cmp, show (Phase.reserved == Phase.reserved) = true by rfl] using claim
      simp at valid
      unfold reserveOne at folded
      simp [Bind.bind, Except.bind, Pure.pure, Except.pure] at folded
      simp [beginRecord, first, record, scopes, shape, storage, elem, valid, folded, auto,
        Bind.bind, Except.bind, Pure.pure, Except.pure, out, owner, top]
    · exact slots.frame fun j le _ => by
        have ne : a.block ≠ j := by omega
        simp [out, ne]
    · intro j lt ne
      simpa [out, Ne.symm ne] using keep j lt

end Theseus.Lifetime
