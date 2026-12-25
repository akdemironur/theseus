import Theseus.Framework.Automatic.Together
import Theseus.ShuffleLaws

/-! Laws of the existing sum provider. A lexical inventory contains both
tags. Partition its support and spatial resources without sorting its
scope or imposing an ambient cover on either component. -/
noncomputable section
namespace Theseus.Framework.Automatic.MixedTable
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α β : Type} {T : Table α} {U : Table β} {xs : List (α ⊕ β)}
  {m out : Memory} {rest : List Scope} {n j cost : Nat} {γ : GName}

def left (xs : List (α ⊕ β)) := xs.filterMap (Sum.elim some (fun _ => none))
def right (xs : List (α ⊕ β)) := xs.filterMap (Sum.elim (fun _ => none) some)

theorem tagged (xs : List (α ⊕ β)) :
    Weave ((left xs).map Sum.inl) ((right xs).map Sum.inr) xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases a with
    | inl a => exact .left ih
    | inr b => exact .right ih

/-- Every binding contributes to names and roots in the same positions.
Only objects with a destructor contribute a pending exit. -/
theorem scope (T : Table α) (U : Table β) (xs : List (α ⊕ β)) :
    Weave (T.scope (left xs)).names (U.scope (right xs)).names ((T.sum U).scope xs).names ∧
    Weave (T.scope (left xs)).owned (U.scope (right xs)).owned ((T.sum U).scope xs).owned ∧
    Weave (T.scope (left xs)).exits (U.scope (right xs)).exits ((T.sum U).scope xs).exits := by
  induction xs with
  | nil => exact ⟨.nil,.nil,.nil⟩
  | cons a xs ih =>
    obtain ⟨names,owned,exits⟩ := ih
    cases a with
    | inl a =>
      refine ⟨.left names,.left owned,?_⟩
      change Weave ((a :: left xs).filterMap T.pending) (U.scope (right xs)).exits
        ((Sum.inl a :: xs).filterMap (T.sum U).pending)
      have tag : (T.sum U).pending (.inl a) = T.pending a := rfl
      rw [List.filterMap_cons,List.filterMap_cons,tag]
      cases T.pending a with
      | none => exact exits
      | some => exact .left exits
    | inr b =>
      refine ⟨.right names,.right owned,?_⟩
      change Weave (T.scope (left xs)).exits ((b :: right xs).filterMap U.pending)
        ((Sum.inr b :: xs).filterMap (T.sum U).pending)
      have tag : (T.sum U).pending (.inr b) = U.pending b := rfl
      rw [List.filterMap_cons,List.filterMap_cons,tag]
      cases U.pending b with
      | none => exact exits
      | some => exact .right exits

theorem charge (T : Table α) (U : Table β) (xs : List (α ⊕ β)) :
    (T.sum U).charge xs = T.charge (left xs) + U.charge (right xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Table.charge,ih]
    cases a with
    | inl a => exact (Nat.add_assoc (T.cost a) _ _).symm
    | inr b => exact Nat.add_left_comm (U.cost b) _ _

private theorem support :
    (T.sum U).book.owns xs j ↔ T.book.owns (left xs) j ∨ U.book.owns (right xs) j := by
  have h := (tagged xs).perm
  exact (Iff.intro (Ledger.owns_perm h) (Ledger.owns_perm h.symm)).trans
    (Ledger.owns_append.trans (or_congr (Table.Inclusion.inl T U).owns
      (Table.Inclusion.inr T U).owns))

theorem disjoint (sep : (T.sum U).separate xs) :
    T.book.owns (left xs) j → U.book.owns (right xs) j → False :=
  fun l r => Table.arrange sep (tagged xs).perm j
    ((Table.Inclusion.inl T U).owns.mpr l) ((Table.Inclusion.inr T U).owns.mpr r)

/-- A present block belongs to exactly one provider. This includes
non-root blocks such as list links and the owner's optional allocation. -/
theorem coverage (frame : Frame (T.sum U).book xs rest n m)
    (sep : (T.sum U).separate xs) (j : Nat) :
    (∃ b, m.blocks[j]? = some (some b)) ↔
      (T.book.owns (left xs) j ∧ ¬U.book.owns (right xs) j) ∨
      (U.book.owns (right xs) j ∧ ¬T.book.owns (left xs) j) := by
  constructor
  · rintro ⟨b,live⟩
    rcases support.mp (frame.cover j b live) with l|r
    · exact .inl ⟨l,disjoint sep l⟩
    · exact .inr ⟨r,fun l => disjoint sep l r⟩
  intro side
  obtain ⟨a,mem,owned⟩ := (support (T := T) (U := U) (xs := xs) (j := j)).mpr
    (side.imp And.left And.left)
  exact (T.sum U).book.present (frame.live a mem) owned

/-- The spatial projection is reversible. Each tag carries just its own
bundle. The ordering check continues to refer to the original inventory. -/
theorem resources (T : Table α) (U : Table β) (γ : GName) (xs : List (α ⊕ β)) :
    (T.sum U).bundle γ xs = iprop(T.bundle γ (left xs) ∗ U.bundle γ (right xs)) := by
  rw [← (Table.Inclusion.inl T U).bundle γ,← (Table.Inclusion.inr T U).bundle γ]
  apply BIBase.BiEntails.to_eq
  exact ⟨(Table.perm (tagged xs).perm).trans Table.split,
    Table.join.trans (Table.perm (tagged xs).perm.symm)⟩

/-- Cleanup does not require complete coverage. A caller's outside
blocks, including their exact contents, survive in both directions. -/
theorem remaining (h : Remaining (T.sum U).book xs rest m out cost) (j : Nat) (b : Block) :
    out.blocks[j]? = some (some b) ↔ m.blocks[j]? = some (some b) ∧
      ¬T.book.owns (left xs) j ∧ ¬U.book.owns (right xs) j := by
  constructor
  · intro live
    obtain ⟨old,other⟩ := h.only _ _ live
    exact ⟨old,not_or.mp (mt support.mpr other)⟩
  rintro ⟨old,l,r⟩
  exact (h.keep _ (Array.getElem?_eq_some_iff.mp old).choose
    (mt support.mp (not_or.mpr ⟨l,r⟩))).trans old

end Theseus.Framework.Automatic.MixedTable
