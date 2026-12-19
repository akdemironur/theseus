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
  {b : Block} {kind : Storage} {xs : List Int}

private theorem next (a : Addr) (xs : List Int) (x : Int) :
    advance a (x :: xs).length = advance (advance a 1) xs.length := by
  simp [Nat.add_comm 1]

private theorem grant
    (contents : ∀ (i : Nat) x, xs[i]? = some x → Slot m (advance a i) b g .int .live (.num x)) :
    inventory γ (before m a) ⊢ |==>
      (inventory γ (before m (advance a xs.length)) ∗ slice γ a g xs) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.length_nil,advance_zero,slice]
    iintro W; imodintro; iframe
  | cons x xs ih =>
    have free : ∀ e, ¬before m a (cellKey a) e := fun _ h => Nat.not_succ_le_self _ (h.2 rfl)
    have tr : ExceptKey (cellKey a) (before m a) (before m (advance a 1)) :=
      fun _ _ _ h => ⟨h.1,fun eq => Nat.le_succ_of_le (h.2 eq)⟩
    have live : before m (advance a 1) (cellKey a) (intEntry g x) :=
      ⟨.element (a := a) (contents 0 x rfl),fun _ => Nat.le_refl _⟩
    have tail := ih (a := advance a 1) (fun i y h => by
      rw [advance_add,Nat.add_comm 1]
      exact contents (i+1) y h)
    rw [next, slice]
    unfold integer cell intEntry at *
    iintro W
    imod inventory.issue free tr live $$ W with ⟨W,X⟩
    imod tail $$ W with ⟨W,Y⟩
    imodintro
    iframe

private theorem collect :
    inventory γ (before m (advance a xs.length)) ∗ slice γ a g xs ⊢
      |==> inventory γ (before m a) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.length_nil,advance_zero,slice]
    iintro ⟨W,-⟩; imodintro; iexact W
  | cons x xs ih =>
    have tr : ExceptKey (cellKey a) (before m (advance a 1)) (before m a) := by
      rintro ⟨j,i⟩ e ne ⟨ok,bound⟩
      refine ⟨ok,?_⟩
      intro same
      have le : i ≤ a.index + 1 := bound same
      have diff : a.index + 1 ≠ i := fun eq => ne (Prod.ext same.symm eq)
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le (Ne.symm diff))
    rw [next, slice]
    unfold integer cell
    iintro ⟨W,X,H⟩
    imod ih (a := advance a 1) $$ [$W $H] with W
    iapply inventory.retire tr $$ [$W $X]

theorem fresh_array (fresh : m.blocks[j]? = none)
    (alloc : Allocation out j b kind .int xs.length)
    (contents : ∀ (i : Nat) x, xs[i]? = some x → Slot out ⟨j,i⟩ b g .int .live (.num x))
    (pres : ∀ (k : Nat) c, m.blocks[k]? = some (some c) → out.blocks[k]? = some (some c))
    (runtime : out.constantFloor = none) :
    heap γ m ⊢ |==> (heap γ out ∗ owner γ j kind .int xs.length ∗ slice γ ⟨j,0⟩ g xs) := by
  have absent : ∀ k e, Valid m k e → k.1 ≠ j := by
    intro k e ok eq
    obtain ⟨c,h⟩ := ok.present
    simp [eq,fresh] at h
  have tr : ExceptKey (ownerKey j) (Valid m) (before out ⟨j,0⟩) := by
    intro k e _ h
    obtain ⟨c,hc⟩ := h.present
    exact ⟨h.transport ((pres _ c hc).trans hc.symm) runtime,
      fun eq => (absent _ _ h eq).elim⟩
  have own : before out ⟨j,0⟩ (ownerKey j) (.owner kind .int xs.length) :=
    ⟨.allocation alloc,fun _ => Nat.le_refl _⟩
  have slots := grant (γ := γ) (m := out) (a := ⟨j,0⟩) (g := g) (b := b) (xs := xs)
    (fun i x h => by simpa [advance] using contents i x h)
  unfold heap owner
  iintro W
  imod inventory.issue (fun _ h => absent _ _ h rfl) tr own $$ W with ⟨W,O⟩
  imod slots $$ W with ⟨W,X⟩
  imodintro
  iframe O X
  iapply inventory.map (P := before out (advance ⟨j,0⟩ xs.length)) (fun _ _ h => h.1) $$ W

theorem retire_array (alloc : Allocation m j b kind .int xs.length)
    (_released : out.blocks[j]? = some none)
    (pres : ∀ k : Nat, k ≠ j → out.blocks[k]? = m.blocks[k]?) (runtime : out.constantFloor = none) :
    heap γ m ∗ owner γ j kind .int xs.length ∗ slice γ ⟨j,0⟩ g xs ⊢ |==> heap γ out := by
  have all : heap γ m ⊢ inventory γ (before m (advance ⟨j,0⟩ xs.length)) := by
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

end Theseus.Logic.Indexed
