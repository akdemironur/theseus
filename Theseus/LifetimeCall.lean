import Theseus.Machine

/-! The call frame of a parameterless user constructor or destructor.
The implicit receiver owns a fresh pointer cell. Its pointee is a distinct
record in earlier storage. Releasing the call frame never follows this pointer. -/

namespace Theseus.Lifetime
open Memory

def thisBlock (n : String) (a : Addr) : Block :=
  { storage := .auto, size := 1, ty := some (.ptr (.record n)), fill := .uninit
    cells := Std.TreeMap.ofList [(0, Value.ptr a)] }

def thisScope (j : Nat) : Scope :=
  { names := [("this", ⟨j, 0⟩)], owned := [j] }

def callFrame (m : Memory) (n : String) (a : Addr) : Memory :=
  { blocks := m.blocks.push (some (thisBlock n a))
    scopes := thisScope m.blocks.size :: m.scopes }

def method (fn n : String) (body : Stmt) : Func :=
  ⟨fn, [⟨"this", .ptr (.record n), false⟩], .void, body, false⟩

/-- Core constructor identifiers can carry an initialization marker. -/
def ctorFn (fn : String) : String :=
  match fn.toList with
  | '{' :: '}' :: cs => String.ofList cs
  | _ => fn

variable {p : Program} {k : Code} {m mid : Memory} {a : Addr} {s : Scope}
  {ss : List Scope} {j extra : Nat} {n fn d : String} {b : Block} {body : Stmt}
  {i : Info} {r : Record} {slot : Option Addr}

theorem fieldOwner_this (sc : m.scopes = s :: ss) (names : s.names = (thisScope j).names)
    (nz : j ≠ 0) (ptr : m.blocks[j]? = some (some (thisBlock n a)))
    (valid : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (bound : a.index < b.size) (plain : b.elements = none) :
    fieldOwner m none = .ok (.loc a) := by
  have get : m.lookup "this" = .ok (.loc ⟨j, 0⟩) := by
    simp [lookup, sc, names, thisScope]
    rfl
  have read : m.load (.loc ⟨j, 0⟩) = .ok (.ptr a) := by
    simp only [load, element, storageAt, nz, ↓reduceIte, ptr]
    rfl
  simp [fieldOwner, get, read, deref, element, storageAt, valid, present, bound, plain,
    Bind.bind, Except.bind]
  rfl

private theorem retire_this (ptr : m.blocks[j]? = some (some (thisBlock n a))) :
    retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
  have lt := (Array.getElem?_eq_some_iff.mp ptr).choose
  cases eq : m.blocks.size with
  | zero => omega
  | succ size => rw [retire, ptr]; rfl

theorem leave_this (sc : m.scopes = s :: ss) (own : s.owned = [j])
    (ptr : m.blocks[j]? = some (some (thisBlock n a))) :
    m.leave = { blocks := m.blocks.setIfInBounds j none, scopes := ss } := by
  simp only [leave, sc, own, List.foldl_cons, List.foldl_nil, ptr, thisBlock, expire]
  rw [retire_this ptr]

/-- A provisional child remaining in the frame on failure belongs to
the enclosing record's storage. Its block survives expiry of the receiver. -/
theorem leave_this_member (sc : m.scopes = s :: ss) (own : s.owned = [extra,j])
    (ptr : m.blocks[j]? = some (some (thisBlock n a)))
    (present : m.blocks[extra]? = some (some b)) (storage : b.storage = .member) :
    m.leave = { blocks := m.blocks.setIfInBounds j none, scopes := ss } := by
  cases b
  cases storage
  simp only [leave, sc, own, List.foldl_cons, List.foldl_nil, present, ptr, thisBlock, expire]
  rw [retire_this ptr]

theorem cleanup_empty (sc : m.scopes = s :: ss) (no : s.exits = []) :
    cleanupCode m = [.expire] := by
  simp [cleanupCode, actions, sc, no, interleaveExits]

private theorem method_entry (k : Code) (vs : Stack)
    (func : p.funcs.find? (·.name == fn) = some (method fn n body))
    (runtime : m.inConstant = false) (room : m.blocks.size < 2^31)
    (valid : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (bound : a.index < b.size) (plain : b.elements = none)
    (tag : b.ty = some (.record n)) (phase : b.phase = .constructing ∨ b.phase = .destroying) :
    enterFunction p fn [.ptr a] k vs m =
      .ok (.live (.exec body :: .endCall fn .void :: k) vs (callFrame m n a)) := by
  have checkedReceiver : m.recordName (.ptr a) = .ok n := by
    rcases phase with phase | phase <;>
      simp +decide [recordName, receiver, deref, recordAt, element, storageAt, valid, present,
        bound, plain, tag, phase, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have bindReceiver :
      bindParam m.enter ⟨"this", .ptr (.record n), false⟩ (.ptr a) = .ok (callFrame m n a) := by
    have limit : ¬ 2147483648 ≤ m.blocks.size := Nat.not_le.mpr room
    simp [bindParam, Memory.bind, reserve, enter, limit]
    rfl
  simp [enterFunction, func, method, runtime, checkedReceiver, bindReceiver,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem record_rows (fs : List Param) (fields : ∀ f ∈ fs, ∃ t, f.ty = .record t) :
    rowSetup i obj fs m = .ok [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨t, ty⟩ := fields f (.head _)
    have next := ih (fun g hg => fields g (.tail _ hg))
    unfold rowSetup at *
    cases ref : f.isRef <;>
      simp only [List.forIn_cons, ty, ref, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> exact next

/-- A parameterless fresh construction has exactly one additional allocation
after record reservation. Its caller resumes at registration only on return. -/
theorem launch_ctor (vs : Stack) (ty : i.ty = .record n)
    (record : p.records.find? (·.name == n) = some r)
    (fields : ∀ f ∈ r.fields, ∃ t, f.ty = .record t)
    (named : (ctorFn fn).isEmpty = false)
    (func : p.funcs.find? (·.name == ctorFn fn) = some (method (ctorFn fn) n body))
    (fresh : replacementSite k = none) (site : constructionSite k = k)
    (arr : arrayDestination k = none) (base : baseDestination k = none)
    (pre : inheritedZero m k = .ok false) (dest : recordDestination m k = .ok slot)
    (begun : m.beginRecord r.fields (some (.record n)) p.records none none false slot =
      .ok (mid, .loc a))
    (runtime : mid.inConstant = false) (room : mid.blocks.size < 2^31)
    (valid : a.block ≠ 0) (present : mid.blocks[a.block]? = some (some b))
    (bound : a.index < b.size) (plain : b.elements = none)
    (single : b.arraySite = none) (tag : b.ty = some (.record n))
    (phase : b.phase = .constructing) :
    launchCtor p i fn [] k vs m false =
      .live (.exec body :: .endCall (ctorFn fn) .void :: .drop ::
        .register (r.dtor.getD "") (.loc a) :: k) vs (callFrame mid n a) := by
  have addr : mid.address (.loc a) = .ok (.ptr a) := by
    simp [address, element, storageAt, valid, present, bound, single, Bind.bind, Except.bind]
    rfl
  have enter := method_entry (.drop :: .register (r.dtor.getD "") (.loc a) :: k)
    vs func runtime room valid present bound plain tag (.inl phase)
  have setup := record_rows (i := i) (m := mid) (obj := .loc a) r.fields fields
  have noScalar : r.fields.any scalarMember = false := by
    apply List.any_eq_false.mpr
    intro f hf
    obtain ⟨t, ht⟩ := fields f hf
    simp [scalarMember, ht]
  have gather0 : gather [] vs = ([], vs) := by simp [gather]
  simp only [launchCtor, fresh, constructObject, ty, record, site, arr, base, pre, dest,
    gather0, noScalar, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, Bool.false_or, begun, constructorBody, setup]
  change checked i (if (ctorFn fn).isEmpty then _ else _) = _
  simp only [named, Bool.false_eq_true, ↓reduceIte, addr]
  exact congrArg (checked i) enter

/-- A named automatic call changes the active record phase and allocates
the receiver. The user body precedes the traversal of its own fields. -/
theorem auto_destroy (k : Code) (vs : Stack) (named : d.isEmpty = false)
    (func : p.funcs.find? (·.name == d) = some (method d n body))
    (barrier : p.funcs.any (fun f => f.name == d && f.nonThrowing) = false)
    (runtime : m.inConstant = false) (room : m.blocks.size < 2^31)
    (valid : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (ix : a.index = 0) (bound : a.index < b.size) (plain : b.elements = none)
    (single : b.arraySite = none) (tag : b.ty = some (.record n))
    (phase : b.phase = .live) (due : b.owedAt = none) :
    autoDestroy p d (.loc a) k vs m =
      .live (.exec body :: .endCall d .void :: .drop :: .destroyMembers (.loc a) :: k)
        vs (callFrame {m with blocks :=
          m.blocks.setIfInBounds a.block (some {b with phase := .destroying})} n a) := by
  let during := {m with blocks := m.blocks.setIfInBounds a.block (some {b with phase := .destroying})}
  have start : m.beginDestruction (.loc a) = .ok during := by
    simp +decide [beginDestruction, storageAt, valid, present, ix, phase,
      Bind.bind, Except.bind, Pure.pure, Except.pure, during]
  have here : during.blocks[a.block]? = some (some {b with phase := .destroying}) := by
    simp [during, (Array.getElem?_eq_some_iff.mp present).choose]
  have addr : during.address (.loc a) = .ok (.ptr a) := by
    simp [address, element, storageAt, valid, here, bound, single, Bind.bind, Except.bind]
    rfl
  have calls := method_entry (.drop :: .destroyMembers (.loc a) :: k)
    vs func (m := during) runtime (by simpa [during] using room)
    valid here bound plain tag (.inr rfl)
  have current : missingReplacement m (.loc a) = none := by
    simp [missingReplacement, present, due]
  simp [autoDestroy, current, destroyObject, named, start, addr,
    barrier, calls, Bind.bind, Except.bind]
  rfl

end Theseus.Lifetime
