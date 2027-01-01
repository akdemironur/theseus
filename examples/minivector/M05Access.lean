import M04Construction

/-! Value-initialized pointer arrays. All slots in the allocation
are live and null on publication. No pointee is created by new[]. -/
namespace Theseus.Library.Dynamic.PointerArray
open Logic Logic.Indexed

variable {m start : Memory} {p : Program} {i ai : Info} {e : Expr}
  {t : Ty} {n k j : Nat} {b : Block}

def reserved (t : Ty) (n : Nat) : Block :=
  {storage := .dynamic true, ty := some (.ptr t), phase := .constructing, size := n,
    scalarPrefix := some 0, fill := .uninit, cells := ∅}

def empty (t : Ty) (n : Nat) : Block :=
  {storage := .dynamic true, ty := some (.ptr t), size := n, fill := .ptr .null, cells := ∅}

private theorem reflTy (u : Ty) : (u == u) = true := by
  induction u with
  | ptr _ ih => exact ih
  | array t n ih =>
    change ((t == t) && (n == n)) = true
    simp [ih]
  | record x => exact beq_self_eq_true x
  | _ => rfl

theorem reserve (scope : Scoped m) (room : m.blocks.size < 2^31) (size : n < 2^32) :
    m.reserveScalarArray (.ptr t) n = .ok (staged m (reserved t n),addr m) := by
  have limit : ¬ (4294967296 ≤ n ∨ 2147483648 ≤ m.blocks.size) :=
    not_or_intro (Nat.not_le.mpr size) (Nat.not_le.mpr room)
  obtain ⟨s,rest,sc,_⟩ := scope
  simp [Memory.reserveScalarArray,Memory.reserve,Memory.scalarElement,limit,sc,
    Bind.bind,Except.bind,Pure.pure,Except.pure,staged]
  exact ⟨rfl,rfl⟩

theorem fill (nz : m.blocks.size ≠ 0) :
    (staged m (reserved t n)).fillScalarTail (addr m) 0 (.ptr .null) =
      .ok (staged m (empty t n)) := by
  simp [Memory.fillScalarTail,Memory.storageAt,addr,nz,reserved,empty,staged,install,
    Memory.scalarElement,Bind.bind,Except.bind,Pure.pure,Except.pure,Array.setIfInBounds,Array.set_push]
  rfl

theorem publish (scope : Scoped m) (nz : m.blocks.size ≠ 0) :
    (staged m (empty t n)).releaseScalarArray (addr m) =
      .ok (install m (empty t n)) := by
  obtain ⟨s,rest,sc,absent⟩ := scope
  have filter : s.owned.filter (· != m.blocks.size) = s.owned := by
    apply List.filter_eq_self.mpr
    intro a mem
    exact bne_iff_ne.mpr (fun eq => absent (eq ▸ mem))
  simp [Memory.releaseScalarArray,Memory.storageAt,addr,nz,empty,staged,install,
    Memory.scalarElement,sc,filter,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem allocate (type : i.ty = .ptr (.ptr t)) (bound : Eval p e m (.num n) m)
    (elem : ai.ty = .array (.ptr t) k) (scope : Scoped m) (nz : m.blocks.size ≠ 0)
    (room : m.blocks.size < 2^31) (size : n < 2^32) :
    Eval p (.newObj i (some e) (some (.initList ai []))) m
      (.ptr (addr m)) (install m (empty t n)) := by
  intro rest vs
  let init := some (Expr.initList ai [])
  let tail := Instr.publishArray i (addr m) :: rest
  refine To.step (u := .live (.eval e :: .allocateArray i init :: rest) vs m) rfl rfl ?_
  refine (bound _ _).trans ?_
  refine To.step (u := .live (.fillTail i (addr m) 0 (.ptr t) :: tail) vs
    (staged m (reserved t n))) ?_ rfl ?_
  · change [enterUnwind (allocateArray i rest m (arrayRequest i init) (.num n :: vs))] = _
    have req : arrayRequest i init = .ok (.scalars (.ptr t) []) := by
      simp only [init,arrayRequest,type,Expr.info,elem,reflTy]
      rfl
    have le : ¬ (n : Int) < (ArrayRequest.scalars (.ptr t) []).count := by
      simp [ArrayRequest.count]
    rw [req,allocateArray,ite_eq_right le,Int.toNat_natCast,beginAllocation,reserve scope room size]
    rfl
  refine To.step (u := .live tail vs (staged m (empty t n))) ?_ rfl ?_
  · change [finishTail i (addr m) 0 (.ptr .null) tail vs (staged m (reserved t n))] = _
    rw [finishTail,fill nz]
  refine Segment.one ?_ rfl
  change [publishArray i (addr m) rest vs (staged m (empty t n))] = _
  rw [publishArray,publish scope nz]

theorem allocation (nz : m.blocks.size ≠ 0) :
    Allocation (install m (empty t n)) m.blocks.size (empty t n) (.dynamic true) (.ptr t) n :=
  ⟨nz,installed _ _,rfl,rfl,rfl⟩

theorem plain (t : Ty) (n : Nat) : Plain (empty t n) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slot (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (lt : j < n) :
    Slot (install m (empty t n)) ⟨m.blocks.size,j⟩ (empty t n) 0 (.ptr t) .live (.ptr .null) :=
  ⟨nz,installed _ _,lt,rfl,rfl,rfl,rfl,trivial,rt⟩

theorem delete (ptr : Eval p e start (.ptr ⟨j,0⟩) m)
    (a : Allocation m j b (.dynamic true) (.ptr t) n) (simple : Plain b) :
    Eval p (.deleteObj i true e) start .unit (released m j) := by
  intro rest vs
  exact To.step rfl rfl ((ptr _ _).trans (free_typed a simple (by simp)))

end Theseus.Library.Dynamic.PointerArray

/-! Characterization of all live pointer slots in one backing allocation,
including a null spare tail. A write preserves all other indices.
The end pointer can be formed even for an empty allocation. -/
namespace Theseus.Library.Dynamic.PointerArray
open Logic Logic.Indexed

structure Table (m : Memory) (j : Nat) (t : Ty) (b : Block) (xs : List Addr) : Prop where
  allocated : Allocation m j b (.dynamic true) (.ptr t) xs.length
  plain : Plain b
  slot : ∀ i d, xs[i]? = some d → Slot m ⟨j,i⟩ b 0 (.ptr t) .live (.ptr d)

namespace Table
variable {p : Program} {m out : Memory} {t : Ty} {j i n : Nat} {b : Block}
  {xs : List Addr} {d : Addr} {l r : Expr} {ia ib : Info}

theorem fresh (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (t : Ty) (n : Nat) :
    Table (install m (empty t n)) m.blocks.size t (empty t n) (List.replicate n .null) := by
  refine ⟨by simpa only [List.length_replicate] using allocation (t := t) (n := n) nz,PointerArray.plain t n,?_⟩
  intro i d atIndex
  have lt : i < n := by simpa using (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [List.getElem?_replicate_of_lt lt] at atIndex
  cases Option.some.inj atIndex
  exact PointerArray.slot nz rt lt

theorem transport (h : Table m j t b xs) (same : out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Table out j t b xs :=
  ⟨⟨h.allocated.nz,same.trans h.allocated.present,h.allocated.storage,h.allocated.ty,
    h.allocated.extent⟩,h.plain,fun _ _ atIndex => (h.slot _ _ atIndex).transport same rt⟩

theorem offset (h : Table m j t b xs) (le : i ≤ xs.length) :
    m.offset (.ptr ⟨j,0⟩) i = .ok (.ptr ⟨j,i⟩) := by
  have ne : ((⟨j,0⟩ : Addr) == .null) = false := by
    change (j == 0 && true) = false
    simp [h.allocated.nz]
  simp [Memory.offset,Memory.storageAt,h.allocated.nz,h.allocated.present,h.allocated.extent,ne,
    Bind.bind,Except.bind,Nat.not_lt_of_ge le,show ¬(i : Int) < 0 by omega]
  rfl

theorem past (h : Table m j t b xs) :
    m.load (.loc ⟨j,xs.length⟩) = .error (.ub "out-of-bounds access") := by
  simp [Memory.load,Memory.element,Memory.storageAt,h.allocated.nz,h.allocated.present,h.allocated.extent]

theorem at_index (h : Table m j t b xs) (base : Eval p l m (.ptr ⟨j,0⟩) m)
    (idx : Eval p r m (.num i) m) (atIndex : xs[i]? = some d) :
    Eval p (.binary ia "[]" l r) m (.loc ⟨j,i⟩) m := by
  have cell := h.slot i d atIndex
  simpa only [Nat.zero_add] using eval_index (info := ia) base idx
    (by simpa only [Nat.zero_add] using cell :
     Slot m ⟨j,0+i⟩ b 0 (.ptr t) .live (.ptr d)) h.plain.elements

theorem read (h : Table m j t b xs) (base : Eval p l m (.ptr ⟨j,0⟩) m)
    (idx : Eval p r m (.num i) m) (atIndex : xs[i]? = some d) :
    Eval p (.cast ib "LValueToRValue" (.binary ia "[]" l r)) m (.ptr d) m :=
  eval_read (h.at_index base idx atIndex) (h.slot _ _ atIndex) (by intro bad; cases bad)

theorem set (h : Table m j t b xs) (atIndex : xs[i]? = some d) (next : Addr) :
    Table (put m ⟨j,i⟩ b (.ptr next)) j t {b with cells := b.cells.insert i (.ptr next)}
      (xs.set i next) := by
  have updated := (h.slot _ _ atIndex).after (w := .ptr next) trivial
  refine ⟨⟨h.allocated.nz,updated.present,h.allocated.storage,h.allocated.ty,
    by simp [h.allocated.extent]⟩, h.plain.update _,?_⟩
  intro k w changed
  by_cases eq : i = k
  · subst k
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atIndex).choose] at changed
    cases Option.some.inj changed
    exact updated
  · rw [List.getElem?_set_ne eq] at changed
    obtain ⟨_,kept⟩ := (h.slot _ _ atIndex).frame (h.slot _ _ changed) (by simp [eq]) (.ptr next)
    cases Option.some.inj (Option.some.inj (updated.present.symm.trans kept.present))
    exact kept

end Table
end Theseus.Library.Dynamic.PointerArray

/-! Physical slot layout for the header's contiguous array of pointers.
It does not assert that pointed-to objects are live. Access additionally
needs the target's designation proof. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.PointerArray

structure LiveTable (m : Memory) (j : Nat) (b : Block) (xs : List Item) (cap : Nat) : Prop where
  positive : 0 < cap
  legal : cap ≤ limit
  space : xs.length ≤ cap
  table : Table m j trackedTy b (slots xs cap)

inductive Backing (m : Memory) : Nat → List Item → Nat → Prop
  | zero : Backing m 0 [] 0
  | live {j b xs cap} : LiveTable m j b xs cap → Backing m j xs cap

variable {m out : Memory} {p : Program} {j i cap : Nat} {b : Block} {x : Item} {xs : List Item}

theorem LiveTable.fresh (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (pos : 0 < cap) (legal : cap ≤ limit) :
    LiveTable (install m (empty trackedTy cap)) m.blocks.size (empty trackedTy cap) [] cap :=
  ⟨pos,legal,Nat.zero_le _,Table.fresh nz rt trackedTy cap⟩

theorem LiveTable.endpoints (h : LiveTable m j b xs cap) :
    m.offset (.ptr ⟨j,0⟩) cap = .ok (.ptr ⟨j,cap⟩) ∧
    m.load (.loc ⟨j,cap⟩) = .error (.ub "out-of-bounds access") := by
  have step := h.table.offset (Nat.le_refl _)
  have past := h.table.past
  rw [slots_length h.space] at step past
  exact ⟨step,past⟩

theorem LiveTable.push (h : LiveTable m j b xs cap) (space : xs.length < cap) (x : Item) :
    LiveTable (put m ⟨j,xs.length⟩ b (.ptr x.loc)) j
      {b with cells := b.cells.insert xs.length (.ptr x.loc)} (xs ++ [x]) cap := by
  refine ⟨h.positive,h.legal,by simp;omega,?_⟩
  rw [← slots_push space]
  exact h.table.set (slots_spare (Nat.le_refl _) space) _

theorem LiveTable.pop (h : LiveTable m j b (xs ++ [x]) cap) :
    LiveTable (put m ⟨j,xs.length⟩ b (.ptr .null)) j
      {b with cells := b.cells.insert xs.length (.ptr .null)} xs cap := by
  have space : xs.length + 1 ≤ cap := by simpa using h.space
  refine ⟨h.positive,h.legal,Nat.le_of_lt space,?_⟩
  rw [← slots_pop space x]
  exact h.table.set (slots_live (x := x) (by simp) cap) _

theorem Backing.transport (h : Backing m j xs cap) (same : out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Backing out j xs cap := by
  cases h with
  | zero => exact .zero
  | live t => exact .live ⟨t.positive,t.legal,t.space,t.table.transport same rt⟩

theorem Backing.space (h : Backing m j xs cap) : xs.length ≤ cap ∧ cap ≤ limit := by
  cases h with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | live t => exact ⟨t.space,t.legal⟩

end Theseus.Library.Mini

/-! Applying the backing-storage rules to the precise source expressions. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.PointerArray

variable {m out : Memory} {p : Program} {j i cap : Nat} {b : Block} {x : Item} {xs : List Item}

theorem allocate (bound : Eval p (Source.readVar "54:25" "d6") m (.num cap) m)
    (scope : Scoped m) (nz : m.blocks.size ≠ 0) (room : m.blocks.size < 2^31)
    (legal : cap ≤ limit) :
    Eval p Source.newSlots m (.ptr (addr m)) (install m (empty trackedTy cap)) :=
  PointerArray.allocate (k := 0) rfl bound rfl scope nz room (byte_bounds legal).1

theorem LiveTable.deallocate (h : LiveTable m j b [] cap) (pos arg : String)
    (ptr : Eval p (Source.load arg Source.data) m (.ptr ⟨j,0⟩) m) :
    Eval p (Source.freeSlots pos arg) m .unit (released m j) :=
  PointerArray.delete ptr h.table.allocated h.table.plain

theorem Backing.at_result (h : Backing m j xs cap) (atIndex : xs[i]? = some x)
    (base : Eval p (Source.load "106:53" Source.data) m (.ptr ⟨j,0⟩) m)
    (idx : Eval p (Source.readVar "106:58" "d16") m (.num i) m)
    (active : m.designate (.ptr x.loc) = .ok (.loc x.loc)) :
    Eval p Source.atResult m (.loc x.loc) m := by
  cases h with
  | zero => simp at atIndex
  | live t =>
    have read := t.table.read (ia := Source.info "106:53" ptrTy .lvalue)
      (ib := Source.info "106:53" ptrTy) base idx (slots_live atIndex _)
    exact Eval.cast (Eval.dereference read active) (by decide) rfl

end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris

structure VectorAt (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  layout : VectorLayout m s phase
  plan : Slot m s.plan (OneField.member s.root 0 (.ptr planTy) (.ptr q.plan.loc))
    0 (.ptr planTy) .live (.ptr q.plan.loc)
  data : Slot m s.data (OneField.member s.root 8 tableTy (.ptr q.ptr))
    0 tableTy .live (.ptr q.ptr)
  count : Slot m s.count (OneField.member s.root 16 .int (.num q.size))
    0 .int .live (.num q.size)
  capacity : Slot m s.capacity (OneField.member s.root 20 .int (.num q.cap))
    0 .int .live (.num q.cap)

variable {m out : Memory} {s : Site} {q : State} {phase : Phase} {k : Key} {e : Entry}

theorem VectorAt.transport (h : VectorAt m s q phase) (keep : ∀ j, s.owns j → Kept m out j)
    (rt : out.constantFloor = none) : VectorAt out s q phase :=
  ⟨h.layout.transport keep rt,
    h.plan.transport (keep _ (by simp [Site.owns,Site.plan])
      (Array.getElem?_eq_some_iff.mp h.plan.present).choose) rt,
    h.data.transport (keep _ (by simp [Site.owns,Site.data])
      (Array.getElem?_eq_some_iff.mp h.data.present).choose) rt,
    h.count.transport (keep _ (by simp [Site.owns,Site.count])
      (Array.getElem?_eq_some_iff.mp h.count.present).choose) rt,
    h.capacity.transport (keep _ (by simp [Site.owns,Site.capacity])
      (Array.getElem?_eq_some_iff.mp h.capacity.present).choose) rt⟩

end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris

structure Ready (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  layout : Layout m s q phase
  vector : VectorAt m s q phase
  table : Backing m q.table q.items q.cap
  items : ∀ x ∈ q.items, ItemAt m q.plan x

variable {m out : Memory} {s : Site} {q next : State} {r : Plan} {x : Item}
  {phase : Phase} {xs : List Item} {k : Key} {e : Entry} {γ : GName}

theorem Ready.runtime (h : Ready m s q phase) : m.constantFloor = none := h.layout.runtime

theorem Ready.transport (h : Ready m s q phase)
    (keep : ∀ j, q.owns s j ∨ q.plan.owns j → Kept m out j)
    (rt : out.constantFloor = none) : Ready out s q phase := by
  refine ⟨h.layout.transport keep rt,h.vector.transport (fun j hj => keep j (.inl (.inl hj))) rt,?_,?_⟩
  · have kept : ∀ j, q.cap ≠ 0 → q.table = j → Kept m out j :=
      fun _ nz eq => keep _ (.inl (.inr (.inl ⟨nz,eq⟩)))
    have table := h.table
    rcases q with ⟨r,j,xs,cap⟩
    cases table with
    | zero => exact .zero
    | live t =>
      exact Backing.transport (.live t)
        (kept _ (Nat.ne_of_gt t.positive) rfl
          (Array.getElem?_eq_some_iff.mp t.table.allocated.present).choose) rt
  · intro x hx
    exact (h.items x hx).transport
      (fun j hj => keep j (.inl (.inr (.inr ⟨x,hx,hj⟩)))) rt

theorem Ready.extend (h : Ready m s q phase) (keep : ∀ j, Kept m out j)
    (rt : out.constantFloor = none) : Ready out s q phase :=
  h.transport (fun j _ => keep j) rt

end Theseus.Library.Mini

/-! Receiver and member access inside an arbitrary active method.
The current field values and table cells come from the spatial view. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

structure Inside (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  vector : VectorAt m s q phase
  receiver : ∃ a, m.lookup "this" = .ok (.loc a) ∧ m.load (.loc a) = .ok (.ptr s.loc)

variable {m : Memory} {s : Site} {q : State} {phase : Phase} {arg : Method.Arg}
  {p : Program} {i : Nat} {x : Item}

abbrev localMem (s : Site) (arg : Method.Arg) (m : Memory) := Method.body cls s.loc arg m

theorem Ready.body (h : Ready m s q phase) : Ready (localMem s arg m) s q phase :=
  h.extend (fun _ lt => Method.prior lt) (Method.runtime h.runtime)

theorem VectorAt.inside (v : VectorAt m s q phase) (distinct : arg.distinct) :
    Inside (localMem s arg m) s q phase := by
  have lt := (Array.getElem?_eq_some_iff.mp v.layout.direct.present).choose
  exact ⟨v.transport (fun _ _ lt => Method.prior lt) (Method.runtime v.layout.direct.runtime),
    Method.receiver distinct (by omega)⟩

namespace Inside

theorem self (h : Inside m s q phase) (pos : String) :
    Eval p (Source.self pos) m (.loc s.loc) m := by
  obtain ⟨a,look,read⟩ := h.receiver
  exact Eval.dereference (Eval.cast (Eval.var look) (by decide) read) h.vector.layout.direct.designate

theorem plan (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.plan) m (.loc s.plan) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"field:MiniVector/plan",false,some s.plan,0⟩) rfl rfl)

theorem data (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.data) m (.loc s.data) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"field:MiniVector/data",false,some s.data,8⟩) rfl rfl)

theorem count (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.count) m (.loc s.count) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"field:MiniVector/n",false,some s.count,16⟩) rfl rfl)

theorem capacity (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.capacity) m (.loc s.capacity) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"field:MiniVector/cap",false,some s.capacity,20⟩) rfl rfl)

theorem loadPlan (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.plan) m (.ptr q.plan.loc) m :=
  eval_read (h.plan pos) h.vector.plan (by intro bad; cases bad)

theorem loadData (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.data) m (.ptr q.ptr) m :=
  eval_read (h.data pos) h.vector.data (by intro bad; cases bad)

theorem loadCount (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.count) m (.num q.size) m :=
  eval_read (h.count pos) h.vector.count (by intro bad; cases bad)

theorem loadCapacity (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.capacity) m (.num q.cap) m :=
  eval_read (h.capacity pos) h.vector.capacity (by intro bad; cases bad)

theorem element {idx : Expr} (h : Inside m s q phase) (r : Ready m s q phase)
    (borrow : q.Borrow i x) (pos index : String) (read : Eval p idx m (.num i) m) :
    Eval p (Source.element pos index idx) m (.loc x.loc) m := by
  have target := (r.items _ borrow.mem).layout.direct.designate
  have base := h.loadData (p := p) index
  have table := r.table
  unfold State.Borrow at borrow
  rcases q with ⟨plan,j,xs,cap⟩
  cases table with
  | zero => simp at borrow
  | live t => exact Eval.dereference (t.table.read base read (slots_live borrow _)) target

end Inside
end Theseus.Library.Mini

/-! Each covered block is present below the allocation frontier.
Restoring the vector after mutation requires a complete live prefix
and a separate plan with the same identity as all its elements. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {r : Plan} {x : Item} {j : Nat}
  {phase : Phase} {b : Budget}

def Occupied (m : Memory) (j : Nat) := ∃ block, m.blocks[j]? = some (some block)

theorem Occupied.lt (h : Occupied m j) : j < m.blocks.size := by
  obtain ⟨_,hb⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).choose

theorem Occupied.live (h : Occupied m j) (dead : m.blocks[j]? = some none) : False := by
  obtain ⟨_,hb⟩ := h
  cases dead.symm.trans hb

theorem PlanLayout.occupied (h : PlanLayout m r) (owned : r.owns j) : Occupied m j := by
  have pos : j = r.root ∨ j = r.allocations.block ∨ j = r.copies.block ∨ j = r.destroyed.block := by
    simp only [Plan.allocations,Plan.copies,Plan.destroyed]
    unfold Plan.owns at owned
    omega
  rcases pos with rfl|rfl|rfl|rfl
  · exact ⟨_,h.direct.present⟩
  · obtain ⟨_,hb⟩ := h.allocations; exact ⟨_,hb⟩
  · obtain ⟨_,hb⟩ := h.copies; exact ⟨_,hb⟩
  · obtain ⟨_,hb⟩ := h.destroyed; exact ⟨_,hb⟩

theorem ItemAt.occupied (h : ItemAt m r x phase) (owned : x.owns j) : Occupied m j := by
  have pos : j = x.root ∨ j = x.payload.block ∨ j = x.plan.block := by
    simp only [Item.payload,Item.plan]
    unfold Item.owns at owned
    omega
  rcases pos with rfl|rfl|rfl
  · exact ⟨_,h.layout.direct.present⟩
  · exact ⟨_,h.payload.present⟩
  · exact ⟨_,h.plan.present⟩

theorem VectorAt.occupied (h : VectorAt m s q phase) (owned : s.owns j) : Occupied m j := by
  have pos : j = s.root ∨ j = s.plan.block ∨ j = s.data.block ∨ j = s.count.block ∨
      j = s.capacity.block := by
    simp only [Site.plan,Site.data,Site.count,Site.capacity]
    unfold Site.owns at owned
    omega
  rcases pos with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,h.layout.direct.present⟩
  · exact ⟨_,h.plan.present⟩
  · exact ⟨_,h.data.present⟩
  · exact ⟨_,h.count.present⟩
  · exact ⟨_,h.capacity.present⟩

theorem Ready.occupied (h : Ready m s q phase) (owned : q.touches s j) : Occupied m j := by
  rcases owned with ((obj|⟨positive,rfl⟩|⟨x,hx,inside⟩)|plan)
  · exact h.vector.occupied obj
  · obtain ⟨_,b,hb,_⟩ := h.layout.table positive
    exact ⟨b,hb⟩
  · exact (h.items x hx).occupied inside
  · exact h.layout.plan.occupied plan

theorem Ready.present (h : Ready m s q phase) (owned : q.touches s j) : j < m.blocks.size :=
  (h.occupied owned).lt

theorem Ready.outside (h : Ready m s q phase) : ¬q.touches s m.blocks.size :=
  fun own => Nat.lt_irrefl _ (h.present own)

theorem Ready.build (v : VectorAt m s q phase) (plan : PlanLayout m q.plan)
    (table : Backing m q.table q.items q.cap) (items : ∀ x ∈ q.items, ItemAt m q.plan x)
    (legal : q.Legal) (external : ∀ j, q.owns s j → ¬q.plan.owns j)
    (distinct : ∀ j, s.owns j → ¬q.dynamic j) :
    Ready m s q phase := by
  refine ⟨⟨v.layout,plan,fun x hx => (items _ hx).layout,?_,?_,legal,external,distinct⟩,v,table,items⟩
  · rcases q with ⟨r,j,xs,cap⟩
    cases table with
    | zero => exact fun _ => rfl
    | live t => exact fun zero => False.elim (Nat.ne_of_gt t.positive zero)
  · rcases q with ⟨r,j,xs,cap⟩
    cases table with
    | zero => exact fun bad => (bad rfl).elim
    | live t => exact fun _ => ⟨plan.direct.runtime,_,t.table.allocated.present,t.table.plain⟩

theorem Ready.reduce (h : Ready m s (q.push x) phase) (v : VectorAt out s q phase)
    (plan : PlanLayout out q.plan) (table : Backing out q.table q.items q.cap)
    (items : ∀ y ∈ q.items, ItemAt out q.plan y) : Ready out s q phase := by
  refine Ready.build v plan table items h.layout.legal.before
    (fun j own => h.layout.external j (State.owns_push.mpr (.inl own))) ?_
  rintro j own (tab|elem)
  · exact h.layout.distinct j own (.inl tab)
  · exact h.layout.distinct j own (.inr (State.inside_push.mpr (.inl elem)))

end Theseus.Library.Mini

/-! The current receiver is a private scalar outside the vector, plan and
all owned allocations. Nested calls may retire slots and elements while
leaving this binding available in the continuing method. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

structure Context (m : Memory) (s : Site) (q : State) : Prop where
  bound : ∃ j : Nat, m.lookup "this" = .ok (.loc ⟨j,0⟩) ∧ j ≠ 0 ∧ ¬q.touches s j ∧
    m.blocks[j]? = some (some (Method.self cls s.loc))

variable {m out : Memory} {s : Site} {q next : State} {r : Plan} {phase : Phase}
  {b : Budget} {d : Nat} {E : Nat → Prop}

theorem Context.enter (h : Context m s q) : Context m.enter s q := by
  obtain ⟨j,look,rest⟩ := h.bound
  exact ⟨j,look,rest⟩

theorem Context.keep (h : Context m s q) (step : Reclaim m out d (q.touches s) E)
    (subset : ∀ j, next.touches s j → q.touches s j) : Context out s next := by
  obtain ⟨j,look,nz,apart,present⟩ := h.bound
  have names : out.lookup "this" = m.lookup "this" := by simp only [Memory.lookup,step.scopes]
  exact ⟨j,names.trans look,nz,fun hit => apart (subset _ hit),
    (step.same _ (Array.getElem?_eq_some_iff.mp present).choose apart).trans present⟩

theorem Context.inside (h : Context m s q) (v : VectorAt m s next phase) :
    Inside m s next phase := by
  obtain ⟨j,look,nz,_,present⟩ := h.bound
  refine ⟨v,⟨j,0⟩,look,?_⟩
  simp only [Memory.load,Memory.element,Memory.storageAt,nz,present,↓reduceIte]
  rfl

theorem Ready.context (h : Ready m s q phase) : Context (localMem s .none m) s q := by
  have small := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  exact ⟨m.blocks.size,rfl,by omega,h.outside,
    by simp [localMem,Memory.enter,Method.frame,Method.Arg.attach]⟩

theorem Ready.enter (h : Ready m s q phase) : Ready m.enter s q phase :=
  h.extend (fun _ _ => rfl) h.runtime

theorem PlanAt.enter (h : PlanAt m r b) : PlanAt m.enter r b :=
  h.transport (fun _ _ _ => rfl) h.layout.direct.runtime

theorem PlanAt.vectorBody (h : PlanAt m r b) : PlanAt (localMem s .none m) r b :=
  h.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.layout.direct.runtime)

theorem Ready.leaveBlock (h : Ready out s q phase) (rt : m.constantFloor = none) :
    Ready ⟨out.blocks,m.scopes⟩ s q phase :=
  h.extend (fun _ _ => rfl) rt

theorem PlanAt.leaveBlock (h : PlanAt out r b) (rt : m.constantFloor = none) :
    PlanAt ⟨out.blocks,m.scopes⟩ r b :=
  h.transport (fun _ _ _ => rfl) rt

theorem Ready.restore (h : Ready out s q phase) (rt : m.constantFloor = none)
    (free : ¬q.touches s m.blocks.size) : Ready (Method.restored m out) s q phase := by
  refine h.transport (out := Method.restored m out) ?_ rt
  intro j owned _
  have ne : m.blocks.size ≠ j := by rintro rfl; exact free owned
  simp [Method.restored,ne]

theorem PlanAt.restore (h : PlanAt out r b) (rt : m.constantFloor = none)
    (free : ¬r.owns m.blocks.size) : PlanAt (Method.restored m out) r b := by
  refine h.transport (out := Method.restored m out) ?_ rt
  intro j owned _
  have ne : m.blocks.size ≠ j := by rintro rfl; exact free owned
  simp [Method.restored,ne]

end Theseus.Library.Mini
