import Theseus.Library.Dynamic.PointerArray
import Theseus.Library.Dynamic.Rules

/-! A pointer table owns a live pointer cell for every slot. Releasing
the allocation consumes the table. Its elements confer no ownership of
the objects to which they point. -/
noncomputable section
namespace Theseus.Library.Dynamic.PointerArray
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def cells (γ : GName) (a : Addr) (t : Ty) (xs : List Addr) : Assertion :=
  region γ a 0 (.ptr t) (xs.map Value.ptr)

def initialized (γ : GName) (m : Memory) (t : Ty) (n : Nat) : Ensures := fun e out ev =>
  iprop(⌜e = .value (.ptr (addr m)) ∧ ev = [] ∧ out = install m (empty t n)⌝ ∗
    owner γ m.blocks.size (.dynamic true) (.ptr t) n ∗
    cells γ (addr m) t (List.replicate n .null))

variable {γ : GName} {m : Memory} {p : Program} {i ai : Info} {e : Expr}
  {t : Ty} {n j k : Nat} {a d : Addr} {b : Block} {xs : List Addr}

theorem issue (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (t : Ty) (n : Nat) :
    heap γ m ⊢ |==> (heap γ (install m (empty t n)) ∗
      owner γ m.blocks.size (.dynamic true) (.ptr t) n ∗
      cells γ (addr m) t (List.replicate n .null)) := by
  have old : ∀ (j : Nat) b, m.blocks[j]? = some (some b) →
      (install m (empty t n)).blocks[j]? = some (some b) := by
    intro j b h
    have lt := (Array.getElem?_eq_some_iff.mp h).choose
    simp [install,Array.getElem?_push,Nat.ne_of_lt lt,h]
  have slots : ∀ (j : Nat) v, (List.replicate n (Value.ptr .null))[j]? = some v →
      Slot (install m (empty t n)) ⟨m.blocks.size,j⟩ (empty t n) 0 (.ptr t) .live v := by
    intro j v h
    have lt : j < n := by simpa using (List.getElem?_eq_some_iff.mp h).choose
    rw [List.getElem?_replicate_of_lt lt] at h
    cases Option.some.inj h
    exact slot nz rt lt
  simpa only [cells,addr,List.map_replicate,List.length_replicate] using
    fresh_region (γ := γ) (kind := .dynamic true) (by simp)
      (by simpa only [List.length_replicate] using allocation (n := n) (t := t) nz)
      slots old rt

theorem borrow_only (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (t : Ty) (n : Nat) :
    ¬ ∀ γ, iprop(heap γ (install m (empty t n)) ∗ cells γ (addr m) t (List.replicate n .null) ⊢
      |==> heap γ (released (install m (empty t n)) m.blocks.size)) :=
  borrow_cannot_free (P := fun γ => cells γ (addr m) t (List.replicate n .null))
    (m := m) (j := m.blocks.size) (n := n) (kind := .dynamic true) (t := .ptr t)
    (fun _ => issue nz rt t n) (released_at (installed m _))

theorem new_rule (type : i.ty = .ptr (.ptr t)) (bound : Eval p e m (.num n) m)
    (elem : ai.ty = .array (.ptr t) k) (scope : Scoped m) (nz : m.blocks.size ≠ 0)
    (rt : m.constantFloor = none) (room : m.blocks.size < 2^31) (size : n < 2^32) :
    Expression γ p (.newObj i (some e) (some (.initList ai []))) m iprop(emp)
      (initialized γ m t n) := by
  intro rest vs
  refine Rule.lift (exit := .value (.ptr (addr m))) (out := install m (empty t n))
    (allocate type bound elem scope nz room size rest vs) ?_
  unfold initialized
  iintro ⟨H,-⟩
  imod issue nz rt t n $$ H with ⟨H,O,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem delete_rule (ptr : Eval p e m (.ptr ⟨j,0⟩) m) (simple : Simple m j) :
    Expression γ p (.deleteObj i true e) m
      iprop(owner γ j (.dynamic true) (.ptr t) xs.length ∗ cells γ ⟨j,0⟩ t xs) (freed m j) := by
  intro rest vs
  have read : heap γ m ∗ owner γ j (.dynamic true) (.ptr t) xs.length ∗
      cells γ ⟨j,0⟩ t xs ⊢ ⌜∃ b, Allocation m j b (.dynamic true) (.ptr t) xs.length⌝ := by
    iintro ⟨H,O,-⟩
    iapply owner_agreement $$ [$H $O]
  apply Rule.inspect read
  rintro ⟨b,h⟩
  obtain ⟨rt,c,hc,plain⟩ := simple
  cases Option.some.inj (Option.some.inj (hc.symm.trans h.present))
  refine Rule.lift (exit := .value .unit) (out := released m j)
    (delete ptr h plain rest vs) ?_
  have close : heap γ m ∗ owner γ j (.dynamic true) (.ptr t) xs.length ∗ cells γ ⟨j,0⟩ t xs ⊢
      |==> heap γ (released m j) := by
    simpa only [cells,List.length_map] using
      retire_region (γ := γ) (vs := xs.map Value.ptr) (g := 0) (kind := .dynamic true)
        (t := .ptr t) (by simpa only [List.length_map] using h)
        (released_at h.present) (fun _ => released_other m) rt
  unfold freed
  iintro H
  imod close $$ H with H
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,released_at h.present⟩

theorem focus (atIndex : xs[k]? = some d) :
    cells γ a t xs ⊢ cell γ (advance a k) 0 (.ptr t) .live (.ptr d) ∗
      ∀ next : Addr, cell γ (advance a k) 0 (.ptr t) .live (.ptr next) -∗
        cells γ a t (xs.set k next) := by
  have mapped : (xs.map Value.ptr)[k]? = some (.ptr d) := by simp [atIndex]
  unfold cells
  iintro X
  ihave ⟨C,K⟩ := region.focus mapped $$ X
  iframe C
  iintro %next C
  rw [List.map_set]
  iapply K $$ %(.ptr next) C

theorem update (old : xs[k]? = some d) (present : Slot m (advance a k) b 0 (.ptr t) .live (.ptr d))
    (next : Addr) :
    heap γ m ∗ cells γ a t xs ⊢
      |==> (heap γ (put m (advance a k) b (.ptr next)) ∗ cells γ a t (xs.set k next)) := by
  iintro ⟨H,X⟩
  ihave ⟨C,K⟩ := focus old $$ X
  imod write present (w := .ptr next) trivial $$ [$H $C] with ⟨H,C⟩
  imodintro
  iframe H
  iapply K $$ %next C

end Theseus.Library.Dynamic.PointerArray
