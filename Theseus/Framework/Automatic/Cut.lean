import Theseus.Framework.Automatic.Drops

/-! Remove precisely the arguments of an operation, carry the remaining
resources through it and replace the arguments in lexical order. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {T : Table α} {p : Program} {m mid out : Memory} {rest : List Scope}
  {xs ys zs : List α} {n j : Nat} {a b : α} {γ : GName} {k : Code} {vs : Stack}

namespace Table

variable {old new : List α} {cost : Nat} {s : State} {e : Exit}

theorem split : T.bundle γ (xs ++ ys) ⊢ T.bundle γ xs ∗ T.bundle γ ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append,bundle]
    iintro B
    iframe
  | cons a xs ih =>
    simp only [List.cons_append,bundle]
    iintro ⟨A,B⟩
    ihave ⟨X,Y⟩ := ih $$ B
    iframe

theorem join : T.bundle γ xs ∗ T.bundle γ ys ⊢ T.bundle γ (xs ++ ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,bundle]
    iintro ⟨-,B⟩
    iexact B
  | cons a xs ih =>
    simp only [List.cons_append,bundle]
    iintro ⟨⟨A,X⟩,Y⟩
    ihave B := ih $$ [$X $Y]
    iframe

def effect (T : Table α) (old new ys : List α) (m : Memory) (rest : List Scope)
    (cost : Nat) (γ : GName) (e : Exit) : Ensures := fun actual out events =>
  iprop(⌜actual = e ∧ events = [] ∧ out.scopes = T.scope ys :: rest ∧ out.constantFloor = none ∧
      Patch T.book old new m out cost⌝ ∗ T.bundle γ new)

theorem transact (ok : Frame T.book xs rest n m) (before : xs.Perm (old ++ zs))
    (after : ys.Perm (new ++ zs)) (disjoint : T.separate ys) (order : T.ordered ys)
    (operation : T.separate old →
      Rule γ p s m (T.bundle γ old) k vs (T.effect old new ys m rest cost γ e)) :
    Rule γ p s m (T.book.resources γ xs) k vs (result T.book ys rest (n+cost) γ e) := by
  have inspect : heap γ m ∗ T.packed γ xs ⊢ ⌜T.separate xs⌝ := by
    iintro ⟨-,H⟩
    ihave ⟨%facts,-⟩ := unpack $$ H
    ipureintro
    exact facts.1
  apply Rule.inspect inspect
  intro sep
  have separated := arrange sep before
  have pairwise := before.pairwise_iff (fun {_ _} => T.symm.symm _ _) |>.mp sep
  have active := operation (List.pairwise_append.mp pairwise).1
  refine Rule.consequence (active.frame (T.bundle γ zs)) ?_ ?_
  · iintro H
    ihave ⟨-,B⟩ := unpack $$ H
    iapply (perm before).trans split $$ B
  intro exit out ev
  unfold effect result
  iintro ⟨⟨%facts,N⟩,Z⟩
  obtain ⟨rfl,rfl,scope,runtime,patch⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,ok.update before after separated scope runtime patch⟩
  dsimp only [book]
  iapply join.trans ((perm after.symm).trans (pack disjoint order)) $$ [$N $Z]

end Table

end Theseus.Framework.Automatic
