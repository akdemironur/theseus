import Theseus.Logic.Slice

/-! Issue and retire contiguous borrows with a separate owner ticket.
An intermediate map for a block at cursor i admits its owner and only
elements with index less than i. The intermediate facts never escape
the update. No finiteness assumption on the caller's frame is needed. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

private def before (m : Memory) (a : Addr) : Facts :=
  fun k e => Valid m k e ∧ (k.1 = a.block → k.2 ≤ a.index)

variable {γ : GName} {m out : Memory} {a : Addr} {j g : Nat}
  {b : Block} {kind : Storage} {t : Ty} {vs : List Value}

private theorem next (a : Addr) (vs : List Value) (x : Value) :
    advance a (x :: vs).length = advance (advance a 1) vs.length := by
  simp [Nat.add_comm 1]

private theorem grant
    (contents : ∀ (i : Nat) x, vs[i]? = some x → Slot m (advance a i) b g t .live x) :
    inventory γ (before m a) ⊢ |==>
      (inventory γ (before m (advance a vs.length)) ∗ region γ a g t vs) := by
  induction vs generalizing a with
  | nil =>
    simp only [List.length_nil,advance_zero,region]
    iintro W; imodintro; iframe
  | cons x vs ih =>
    have free : ∀ e, ¬before m a (cellKey a) e := fun _ h => Nat.not_succ_le_self _ (h.2 rfl)
    have tr : ExceptKey (cellKey a) (before m a) (before m (advance a 1)) :=
      fun _ _ _ h => ⟨h.1,fun eq => Nat.le_succ_of_le (h.2 eq)⟩
    have live : before m (advance a 1) (cellKey a) (.cell g t .live x) :=
      ⟨.element (a := a) (contents 0 x rfl),fun _ => Nat.le_refl _⟩
    have tail := ih (a := advance a 1) (fun i y h => by
      rw [advance_add,Nat.add_comm 1]
      exact contents (i+1) y h)
    rw [next, region]
    unfold cell at *
    iintro W
    imod inventory.issue free tr live $$ W with ⟨W,X⟩
    imod tail $$ W with ⟨W,Y⟩
    imodintro
    iframe

private theorem collect :
    inventory γ (before m (advance a vs.length)) ∗ region γ a g t vs ⊢
      |==> inventory γ (before m a) := by
  induction vs generalizing a with
  | nil =>
    simp only [List.length_nil,advance_zero,region]
    iintro ⟨W,-⟩; imodintro; iexact W
  | cons x vs ih =>
    have tr : ExceptKey (cellKey a) (before m (advance a 1)) (before m a) := by
      rintro ⟨j,i⟩ e ne ⟨ok,bound⟩
      refine ⟨ok,?_⟩
      intro same
      have le : i ≤ a.index + 1 := bound same
      have diff : a.index + 1 ≠ i := fun eq => ne (Prod.ext same.symm eq)
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le (Ne.symm diff))
    rw [next, region]
    unfold cell
    iintro ⟨W,X,H⟩
    imod ih (a := advance a 1) $$ [$W $H] with W
    iapply inventory.retire tr $$ [$W $X]

theorem fresh_region (fresh : m.blocks[j]? = none)
    (alloc : Allocation out j b kind t vs.length)
    (contents : ∀ (i : Nat) x, vs[i]? = some x → Slot out ⟨j,i⟩ b g t .live x)
    (pres : ∀ (k : Nat) c, m.blocks[k]? = some (some c) → out.blocks[k]? = some (some c))
    (runtime : out.constantFloor = none) :
    heap γ m ⊢ |==> (heap γ out ∗ owner γ j kind t vs.length ∗ region γ ⟨j,0⟩ g t vs) := by
  have absent : ∀ k e, Valid m k e → k.1 ≠ j := by
    intro k e ok eq
    obtain ⟨c,h⟩ := ok.present
    simp [eq,fresh] at h
  have tr : ExceptKey (ownerKey j) (Valid m) (before out ⟨j,0⟩) := by
    intro k e _ h
    obtain ⟨c,hc⟩ := h.present
    exact ⟨h.transport ((pres _ c hc).trans hc.symm) runtime,
      fun eq => (absent _ _ h eq).elim⟩
  have own : before out ⟨j,0⟩ (ownerKey j) (.owner kind t vs.length) :=
    ⟨.allocation alloc,fun _ => Nat.le_refl _⟩
  have slots := grant (γ := γ) (m := out) (a := ⟨j,0⟩) (g := g) (b := b) (vs := vs)
    (fun i x h => by simpa [advance] using contents i x h)
  unfold heap owner
  iintro W
  imod inventory.issue (fun _ h => absent _ _ h rfl) tr own $$ W with ⟨W,O⟩
  imod slots $$ W with ⟨W,X⟩
  imodintro
  iframe O X
  iapply inventory.map (P := before out (advance ⟨j,0⟩ vs.length)) (fun _ _ h => h.1) $$ W

theorem retire_region (alloc : Allocation m j b kind t vs.length)
    (_released : out.blocks[j]? = some none)
    (pres : ∀ k : Nat, k ≠ j → out.blocks[k]? = m.blocks[k]?) (runtime : out.constantFloor = none) :
    heap γ m ∗ owner γ j kind t vs.length ∗ region γ ⟨j,0⟩ g t vs ⊢ |==> heap γ out := by
  have all : heap γ m ⊢ inventory γ (before m (advance ⟨j,0⟩ vs.length)) := by
    apply inventory.map
    intro k e ok
    refine ⟨ok,?_⟩
    intro same
    cases ok with
    | allocation _ => exact Nat.zero_le _
    | @element d c _ _ _ _ s =>
      change d.block = j at same
      have eq := s.present
      rw [same,alloc.present] at eq
      cases Option.some.inj (Option.some.inj eq)
      have := s.bound
      rw [alloc.extent] at this
      simp only [cellKey,advance,Nat.zero_add]; omega
  have tr : ExceptKey (ownerKey j) (before m ⟨j,0⟩) (Valid out) := by
    rintro ⟨k,i⟩ _ ne ⟨h,bound⟩
    apply h.transport _ runtime
    apply pres
    intro eq
    have zero : i ≤ 0 := bound eq
    exact ne (Prod.ext eq.symm (Nat.eq_zero_of_le_zero zero).symm)
  iintro ⟨W,O,X⟩
  ihave W := all $$ W
  imod collect $$ [$W $X] with W
  unfold heap owner
  iapply inventory.retire tr $$ [$W $O]

section
variable {xs : List Int}

theorem fresh_array (fresh : m.blocks[j]? = none)
    (alloc : Allocation out j b kind .int xs.length)
    (contents : ∀ (i : Nat) x, xs[i]? = some x → Slot out ⟨j,i⟩ b g .int .live (.num x))
    (pres : ∀ (k : Nat) c, m.blocks[k]? = some (some c) → out.blocks[k]? = some (some c))
    (runtime : out.constantFloor = none) :
    heap γ m ⊢ |==> (heap γ out ∗ owner γ j kind .int xs.length ∗ slice γ ⟨j,0⟩ g xs) := by
  have all : ∀ (i : Nat) x, (xs.map Value.num)[i]? = some x →
      Slot out ⟨j,i⟩ b g .int .live x := by
    intro i x h
    rw [List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨y,hy,rfl⟩ := h
    exact contents i y hy
  simpa only [region.numbers,List.length_map] using
    fresh_region (γ := γ) fresh (by simpa only [List.length_map] using alloc)
      all pres runtime

theorem retire_array (alloc : Allocation m j b kind .int xs.length)
    (_released : out.blocks[j]? = some none)
    (pres : ∀ k : Nat, k ≠ j → out.blocks[k]? = m.blocks[k]?) (runtime : out.constantFloor = none) :
    heap γ m ∗ owner γ j kind .int xs.length ∗ slice γ ⟨j,0⟩ g xs ⊢ |==> heap γ out := by
  simpa only [region.numbers,List.length_map] using
    retire_region (γ := γ) (g := g) (vs := xs.map Value.num) (kind := kind)
      (t := .int) (b := b) (by simpa only [List.length_map] using alloc)
      _released pres runtime

end

theorem stale_owner {n : Nat} (dead : m.blocks[j]? = some none) :
    heap γ m ∗ owner γ j kind t n ⊢ False := by
  refine owner_agreement.trans ?_
  iintro %owned
  obtain ⟨_,a⟩ := owned
  have := a.present
  simp [dead] at this

/-- Even a borrower who has reassembled *every* element cannot update the
heap to one where the allocation is dead. Freshness witnesses a consistent
starting world. Frame the separately retained ticket across the proposed
update and use soundness to refute the resulting inconsistency. -/
theorem borrow_cannot_free {dead : Memory} {n : Nat} {P : GName → Assertion}
    (issue : ∀ γ, iprop(heap γ m ⊢ |==> (heap γ out ∗ owner γ j kind t n ∗ P γ)))
    (gone : dead.blocks[j]? = some none) :
    ¬ ∀ γ, iprop(heap γ out ∗ P γ ⊢ |==> heap γ dead) := by
  intro free
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜False⌝) from ?_).trans bupd_elim
  have start : ⊢ |==> ∃ γ, heap γ m := inventory.allocate _
  imod start with ⟨%γ,W⟩
  imod issue γ $$ W with ⟨W,O,X⟩
  imod free γ $$ [$W $X] with W
  imodintro
  ihave %bad := stale_owner gone $$ [$W $O]
  contradiction

end Theseus.Logic.Indexed
