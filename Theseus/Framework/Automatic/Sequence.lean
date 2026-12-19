import Theseus.Framework.Automatic.Table

/-! Fold arbitrary item costs and destructor contracts right-to-left in
source order. Events are concatenated at the actual continuation. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {T : Table α} {p : Program} {m mid out : Memory} {rest : List Scope}
  {xs ys zs : List α} {n j : Nat} {a b : α} {γ : GName} {k : Code} {vs : Stack}

namespace Table

def charge (T : Table α) : List α → Nat
  | [] => 0
  | a::xs => T.cost a + charge T xs

def code (T : Table α) (xs : List α) : Code :=
  xs.map fun a => .destroy (T.entry a).1 (T.entry a).2

structure Step (T : Table α) (a : α) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + T.cost a
  zero : out.blocks[0]? = some none
  runtime : out.constantFloor = none
  keep : ∀ j, j < m.blocks.size → j ∉ T.owned a → out.blocks[j]? = m.blocks[j]?
  expired : ∀ j ∈ T.owned a, out.blocks[j]? = some none
  retired : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none

def Destructor (T : Table α) (p : Program) :=
  ∀ {m γ k vs} a, T.valid m a → m.blocks.size + T.cost a ≤ 2^31 →
    Rule γ p (.live (.destroy (T.entry a).1 (T.entry a).2 :: k) vs m) m (T.resource γ a)
      k vs (fun e out _ => iprop(⌜e = .fall ∧ T.Step a m out⌝))

structure Cleared (T : Table α) (xs : List α) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + T.charge xs
  keep : ∀ j, j < m.blocks.size → ¬T.book.owns xs j → out.blocks[j]? = m.blocks[j]?
  only : ∀ j b, out.blocks[j]? = some (some b) →
    m.blocks[j]? = some (some b) ∧ ¬T.book.owns xs j

theorem Cleared.cons (head : T.Step a m mid) (tail : T.Cleared xs mid out) :
    T.Cleared (a::xs) m out := by
  have owns : ∀ j, T.book.owns (a::xs) j ↔ j ∈ T.owned a ∨ T.book.owns xs j := by
    simp [Ledger.owns,book]
  refine ⟨tail.scopes.trans head.scopes,by rw [tail.size,head.size,charge,Nat.add_assoc],?_,?_⟩
  · intro j lt outside
    rw [owns,not_or] at outside
    exact (tail.keep j (by rw [head.size]; omega) outside.2).trans (head.keep j lt outside.1)
  intro j b alive
  obtain ⟨before,other⟩ := tail.only j b alive
  have ne : mid.blocks[j]? ≠ some none := by simp [before]
  have prior := Nat.lt_of_not_ge (fun ge => ne (head.retired j ge
    (Array.getElem?_eq_some_iff.mp before).choose))
  have untouched : j ∉ T.owned a := fun h => ne (head.expired j h)
  exact ⟨(head.keep _ prior untouched).symm.trans before,
    (not_congr (owns j)).mpr (not_or.mpr ⟨untouched,other⟩)⟩

theorem remaining (valid : ∀ b ∈ xs, T.valid m b) (disjoint : ∀ b ∈ xs, T.apart a b)
    (first : T.Step a m out) :
    ∀ b ∈ xs, T.valid out b := by
  intro b mem
  have live := valid b mem
  exact T.keep live (fun j w => first.keep j (T.book.bound live w)
    (fun h => disjoint _ mem j h w)) first.zero first.runtime

theorem Destructor.all (spec : T.Destructor p) (live : ∀ a ∈ xs, T.valid m a)
    (apart : T.separate xs) (room : m.blocks.size + T.charge xs ≤ 2^31) :
    Rule γ p (.live (T.code xs ++ k) vs m) m (T.bundle γ xs) k vs
      (fun e out _ => iprop(⌜e = .fall ∧ T.Cleared xs m out⌝)) := by
  induction xs generalizing m with
  | nil =>
    refine Rule.lift (out := m) (exit := .fall) (word := []) Segment.refl ?_
    iintro ⟨W,-⟩
    imodintro
    iframe W
    ipureintro
    exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ h => ⟨h,by simp [Ledger.owns]⟩⟩
  | cons a xs ih =>
    obtain ⟨apart,sep⟩ := List.pairwise_cons.mp apart
    rw [charge] at room
    have first := spec (γ := γ) (k := T.code xs ++ k) (vs := vs) a
      (live a (.head _)) (by omega)
    rw [bundle]
    intro hist post frame next
    refine first.frame (T.bundle γ xs) hist post frame ?_
    intro e mid v
    iintro ⟨W,⟨%facts,Tail⟩,F⟩
    obtain ⟨rfl,head⟩ := facts
    have valid := remaining (fun b h => live b (.tail _ h)) apart head
    have tail := ih valid sep (by rw [head.size]; omega)
    simp only [resume]
    iapply tail (hist ++ v) post frame (fun e out w => by
      iintro ⟨W,%post,F⟩
      obtain ⟨rfl,last⟩ := post
      rw [List.append_assoc]
      iapply next .fall out (v ++ w)
      iframe W F
      ipureintro
      exact ⟨rfl,last.cons head⟩) $$ [$W $Tail $F]

end Table

end Theseus.Framework.Automatic
