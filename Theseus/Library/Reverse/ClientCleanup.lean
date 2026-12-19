import Theseus.Library.Reverse.ClientRules

/-! Closed scope of automatic scalar and int-array objects. All live storage
blocks are covered by the scope. Expiration retires one block at a time and
consumes both its allocation and all of its indexed element permissions. -/

noncomputable section
namespace Theseus.Library.Reverse.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

def Plain (b : Block) : Prop := b.storage = .auto ∧ b.whole = none ∧ b.elements = none ∧
  b.pending = none ∧ b.fields = []

structure Footprint (m : Memory) (ids : List Nat) : Prop where
  scopes : ∃ names, m.scopes = [{ names, owned := ids }, {}]
  complete : ∀ (j : Nat) b, m.blocks[j]? = some (some b) → j ∈ ids ∧ Plain b

def Empty (m : Memory) : Prop := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)

variable {m out : Memory} {j i n : Nat} {ids : List Nat} {b : Block}
  {names : List (String × Addr)} {γ : GName}

theorem Footprint.declared {id : String} {xs : List Int} :
    Footprint ((site id).after xs) [home id] := by
  refine ⟨⟨[(id,(site id).addr)],rfl⟩,?_⟩
  intro k c hc
  have lt : k < 2 := (Array.getElem?_eq_some_iff.mp hc).choose
  have one : k = home id := by
    change k = 1
    by_cases zero : k = 0
    · subst k; cases hc
    · omega
  subst k
  have eq : some (some (Site.result xs)) = some (some c) := hc
  cases Option.some.inj (Option.some.inj eq)
  exact ⟨by simp,rfl,rfl,rfl,rfl,rfl⟩

theorem Footprint.restored (h : Footprint m ids) (r : Restored m out ⟨j,i⟩ n)
    (atIndex : ∃ b, m.blocks[j]? = some (some b)) : Footprint out ids := by
  obtain ⟨names,eq⟩ := h.scopes
  refine ⟨⟨names, r.scopes.trans eq⟩, ?_⟩
  intro k c hc
  by_cases same : k = j
  · subst k
    obtain ⟨b,hb⟩ := atIndex
    obtain ⟨cells, changed⟩ := r.buffer b hb
    cases Option.some.inj (Option.some.inj (hc.symm.trans changed))
    exact h.complete j b hb
  · by_cases old : k < m.blocks.size
    · exact h.complete _ _ ((r.other _ old same).symm.trans hc)
    · have lt := (Array.getElem?_eq_some_iff.mp hc).choose
      simp [r.retired k (Nat.le_of_not_lt old) lt] at hc

def pop (m : Memory) (j : Nat) (ids : List Nat) (names : List (String × Addr)) : Memory :=
  ⟨m.blocks.setIfInBounds j none, [{ names, owned := ids }, {}]⟩

theorem popped (present : m.blocks[j]? = some (some b)) :
    (pop m j ids names).blocks[j]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  simp [pop,Array.setIfInBounds,lt]

theorem other (k : Nat) (ne : k ≠ j) :
    (pop m j ids names).blocks[k]? = m.blocks[k]? := by
  simp [pop,Array.setIfInBounds]
  split <;> simp [Ne.symm ne]

theorem Footprint.pop (h : Footprint m (j::ids)) (present : m.blocks[j]? = some (some b)) :
    Footprint (Client.pop m j ids names) ids := by
  refine ⟨⟨names,rfl⟩,?_⟩
  intro k c hc
  have ne : k ≠ j := by
    intro eq
    subst k
    simp [popped present] at hc
  rw [other _ ne] at hc
  simpa [ne] using h.complete _ _ hc

theorem Footprint.step (h : Footprint m (j::ids)) (present : m.blocks[j]? = some (some b))
    (eq : m.scopes = [{ names, owned := j::ids }, {}]) :
    m.leave = (Client.pop m j ids names).leave := by
  obtain ⟨auto,whole,elements,pending,fields⟩ := (h.complete _ _ present).2
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have retire : Memory.retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ n => simp [Memory.retire,present,whole,elements,pending,fields]
  cases b
  simp only at auto
  subst_vars
  simp [Memory.leave,eq,present,Memory.expire,retire,Client.pop]

abbrev Objects := List (Nat × List Int)

def issued (γ : GName) : Objects → Assertion
  | [] => iprop(emp)
  | (j,xs) :: rest => iprop(owner γ j .auto .int xs.length ∗
    slice γ ⟨j,0⟩ 0 xs ∗ issued γ rest)

/-- Retire one automatic region. The caller supplies the rule for its
typed contents and the cleanup of any earlier declarations. -/
private theorem cleanup_cons {xs F : Assertion} {t : Ty}
    (h : Footprint m (j::ids))
    (retire : ∀ c, Allocation m j c .auto t n →
      ∀ out : Memory, out.blocks[j]? = some none →
      (∀ k : Nat, k ≠ j → out.blocks[k]? = m.blocks[k]?) → out.constantFloor = none →
      iprop(heap γ m ∗ owner γ j .auto t n ∗ xs ⊢ |==> heap γ out))
    (rest : ∀ out, Footprint out ids →
      iprop(heap γ out ∗ F ⊢ |==> (heap γ out.leave ∗ ⌜Empty out.leave ∧ out.leave.scopes = [{}]⌝))) :
    heap γ m ∗ owner γ j .auto t n ∗ xs ∗ F ⊢
      |==> (heap γ m.leave ∗ ⌜Empty m.leave ∧ m.leave.scopes = [{}]⌝) := by
  obtain ⟨names, eq⟩ := h.scopes
  iintro ⟨W,O,S,F⟩
  ihave %own := owner_agreement $$ [$W $O]
  obtain ⟨b,hb⟩ := own
  rw [h.step hb.present eq]
  have retire := retire b hb (pop m j ids names) (popped hb.present) other rfl
  imod retire $$ [$W $O $S] with W
  iapply rest _ (h.pop hb.present) $$ [$W $F]

theorem cleanup {objects : Objects} (h : Footprint m (objects.map Prod.fst)) :
    heap γ m ∗ issued γ objects ⊢ |==> (heap γ m.leave ∗ ⌜Empty m.leave ∧ m.leave.scopes = [{}]⌝) := by
  induction objects generalizing m with
  | nil =>
    obtain ⟨names, eq⟩ := h.scopes
    have same : m.leave.blocks = m.blocks := by simp [Memory.leave, eq]
    have runtime : m.leave.constantFloor = none := by simp [Memory.leave,eq,Memory.constantFloor]
    have clean : Empty m.leave := by
      intro j b hb
      rw [same] at hb
      exact List.not_mem_nil (h.complete j b hb).1
    iintro ⟨W,-⟩
    imodintro
    ihave W := heap.transport (fun _ _ e => same.symm ▸ e) runtime $$ W
    iframe
    ipureintro
    exact ⟨clean,by simp [Memory.leave,eq]⟩
  | cons o rest ih =>
    obtain ⟨j,xs⟩ := o
    exact cleanup_cons h (fun _ a _ => retire_array a) (fun _ => ih)

abbrev Locals := List (Nat × Ty × List Value)

def regions (γ : GName) : Locals → Assertion
  | [] => iprop(emp)
  | (j,t,vs) :: rest => iprop(owner γ j .auto t vs.length ∗
    region γ ⟨j,0⟩ 0 t vs ∗ regions γ rest)

/-- Cleanup for mixed scalar types, including a pointer whose pointee
has already been deleted. The pointer value is never dereferenced. -/
theorem cleanup_regions {objects : Locals} (h : Footprint m (objects.map Prod.fst)) :
    heap γ m ∗ regions γ objects ⊢ |==> (heap γ m.leave ∗ ⌜Empty m.leave ∧ m.leave.scopes = [{}]⌝) := by
  induction objects generalizing m with
  | nil => exact cleanup (objects := []) h
  | cons o rest ih =>
    obtain ⟨j,t,vs⟩ := o
    exact cleanup_cons h (fun _ a _ => retire_region a) (fun _ => ih)

private theorem finish_with {p : Program} {answer : Int} {e : Expr} {P : Assertion}
    (h : Footprint m ids) (val : Eval p e m (.num answer) m)
    (clean : heap γ m ∗ P ⊢ |==> (heap γ m.leave ∗ ⌜Empty m.leave ∧ m.leave.scopes = [{}]⌝)) :
    heap γ m ∗ P ⊢ wp p (.live (code [.ret (some e)]) [] m) [] (result answer) := by
  obtain ⟨names,eq⟩ := h.scopes
  have noActions : m.actions = [] := by simp [Memory.actions,eq,Memory.interleaveExits]
  apply To.wp (Arguments.ret val)
  apply To.wp (Arguments.jumpScope noActions)
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod clean $$ H with ⟨W,%clean⟩
  imodintro
  have noOuter : m.leave.actions = [] := by
    simp [Memory.actions,clean.2,Memory.interleaveExits]
  iapply (Arguments.mainReturn noOuter).wp (wp_end ?_) $$ W
  iintro _
  unfold result results
  ipureintro
  rfl

theorem finish {p : Program} {answer : Int} {e : Expr} {objects : Objects}
    (h : Footprint m (objects.map Prod.fst)) (val : Eval p e m (.num answer) m) :
    heap γ m ∗ issued γ objects ⊢
      wp p (.live (code [.ret (some e)]) [] m) [] (result answer) :=
  finish_with h val (cleanup h)

theorem finish_regions {p : Program} {answer : Int} {e : Expr} {objects : Locals}
    (h : Footprint m (objects.map Prod.fst)) (val : Eval p e m (.num answer) m) :
    heap γ m ∗ regions γ objects ⊢
      wp p (.live (code [.ret (some e)]) [] m) [] (result answer) :=
  finish_with h val (cleanup_regions h)

end Theseus.Library.Reverse.Client
