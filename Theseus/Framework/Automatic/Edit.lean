import Theseus.Framework.Automatic.Ledger

/-! Focus one lexical binding while allowing a second focus in its
complement. Edits pair two permutations, so reassembly restores the
source order even when the two operands appear in the opposite order. -/
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed

inductive Edit {α : Type} (name : α → String) (id : String) (a b : α) :
    List α → List α → List α → List α → Prop where
  | here {tail tail'} (hit : name a = id) : Edit name id a b (a::tail) tail tail' (b::tail')
  | there {c d xs ys tail tail'} (miss : name c ≠ id) (next : Edit name id a b xs tail tail' ys) :
      Edit name id a b (c::xs) (c::tail) (d::tail') (d::ys)

variable {α : Type} {L : Ledger α} {m out : Memory} {rest : List Scope}
  {xs ys old new tail tail' : List α} {n d j : Nat} {a b c : α}
  {name : α → String} {id : String}

theorem Edit.before (cut : Edit name id a b xs tail tail' ys) : xs.Perm (a::tail) := by
  induction cut with
  | here => exact .refl _
  | there _ _ ih => exact (List.Perm.cons _ ih).trans (.swap _ _ _)

theorem Edit.after (cut : Edit name id a b xs tail tail' ys) : ys.Perm (b::tail') := by
  induction cut with
  | here => exact .refl _
  | there _ _ ih => exact (List.Perm.cons _ ih).trans (.swap _ _ _)

theorem Ledger.owns_append :
    L.owns (old ++ tail) j ↔ L.owns old j ∨ L.owns tail j := by
  simp [Ledger.owns,or_and_right,exists_or]

theorem Ledger.owns_perm (p : xs.Perm ys) (h : L.owns xs j) : L.owns ys j := by
  obtain ⟨b,m,w⟩ := h
  exact ⟨b,p.mem_iff.mp m,w⟩

def Separate (L : Ledger α) (old tail : List α) :=
  ∀ j, L.owns old j → L.owns tail j → False

structure Patch (L : Ledger α) (old new : List α) (m out : Memory) (cost : Nat) : Prop where
  live : ∀ a ∈ new, L.valid out a
  size : out.blocks.size = m.blocks.size + cost
  idle : ∀ j, j < m.blocks.size → ¬L.owns old j → out.blocks[j]? = m.blocks[j]?
  paid : ∀ j, L.owns old j → L.owns new j ∨ out.blocks[j]? = some none
  added : ∀ j b, m.blocks.size ≤ j → out.blocks[j]? = some (some b) → L.owns new j

theorem Frame.update (h : Frame L xs rest n m)
    (first : xs.Perm (old ++ tail)) (last : ys.Perm (new ++ tail))
    (separate : Separate L old tail) (scopes : out.scopes = L.scope ys :: rest)
    (rt : out.constantFloor = none)
    (patch : Patch L old new m out d) :
    Frame L ys rest (n+d) out := by
  have outside : ¬L.owns old 0 := by
    rintro ⟨a,mem,owned⟩
    have valid := h.live a (first.mem_iff.mpr (List.mem_append_left tail mem))
    obtain ⟨_,live⟩ := L.present valid owned
    cases live.symm.trans h.zero
  have zero := (patch.idle _ (Nat.pos_of_ne_zero h.nz) outside).trans h.zero
  refine ⟨?_,scopes,zero,rt,?_,patch.size.trans (congrArg (· + d) h.size)⟩
  · intro a mem
    rcases List.mem_append.mp (last.mem_iff.mp mem) with used|untouched
    · exact patch.live _ used
    have valid := h.live a (first.mem_iff.mpr (List.mem_append_right _ untouched))
    exact L.preserve valid (fun j owned => patch.idle j (L.bound valid owned)
      (fun touched => separate j touched ⟨a,untouched,owned⟩)) zero rt
  · intro j b live
    apply Ledger.owns_perm last.symm
    rw [Ledger.owns_append]
    by_cases fresh : m.blocks.size ≤ j
    · exact .inl (patch.added _ _ fresh live)
    by_cases touched : L.owns old j
    · rcases patch.paid _ touched with valid|expired
      · exact .inl valid
      · cases live.symm.trans expired
    have earlier := (patch.idle j (Nat.lt_of_not_ge fresh) touched).symm.trans live
    have prior := Ledger.owns_perm first (h.cover _ _ earlier)
    exact .inr ((Ledger.owns_append.mp prior).resolve_left touched)

end Theseus.Framework.Automatic
