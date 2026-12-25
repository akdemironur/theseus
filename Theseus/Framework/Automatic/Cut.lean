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

/-- A local operation specifies the scopes it leaves behind. Its patch and
    resources mention only the bindings that it consumes and produces. -/
abbrev localEffect (T : Table α) (old new : List α) (m : Memory) (scopes : List Scope)
    (cost : Nat) (γ : GName) (e : Exit) : Ensures := fun actual out events =>
  iprop(⌜actual = e ∧ events = [] ∧ out.scopes = scopes ∧ out.constantFloor = none ∧
      Patch T.book old new m out cost⌝ ∗ T.bundle γ new)

def effect (T : Table α) (old new ys : List α) (m : Memory) (rest : List Scope)
    (cost : Nat) (γ : GName) (e : Exit) : Ensures :=
  T.localEffect old new m (T.scope ys :: rest) cost γ e

/-- The right time to run an exit can depend on the older bindings.
A policy supplies only a proposition about a complete inventory. The
provider must still prove actual cleanup under that proposition. -/
def packedWith (T : Table α) (ready : List α → Prop) (γ : GName) (xs : List α) : Assertion :=
  match xs with
  | [] => iprop(emp)
  | _::_ => iprop(⌜T.separate xs ∧ ready xs⌝ ∗ T.bundle γ xs)

def bookWith (T : Table α) (ready : List α → Prop) : Ledger α :=
  { T.book with resources := T.packedWith ready }

variable {ready : List α → Prop}

theorem separateWith :
    T.packedWith ready γ xs ⊢ ⌜T.separate xs⌝ ∗ T.bundle γ xs := by
  cases xs with
  | nil =>
    simp only [packedWith,bundle]
    iintro _
    iframe
    ipureintro
    exact .nil
  | cons =>
    simp only [packedWith]
    iintro ⟨%facts,B⟩
    iframe B
    ipureintro
    exact facts.1

theorem packWith (apart : T.separate xs) (order : ready xs) :
    T.bundle γ xs ⊢ T.packedWith ready γ xs := by
  cases xs with
  | nil => exact .rfl
  | cons =>
    rw [packedWith]
    iintro B
    iframe B
    ipureintro
    exact ⟨apart,order⟩

theorem forget (ok : Frame (T.bookWith ready) xs rest n m) : Frame T.book xs rest n m :=
  ⟨ok.live,ok.scopes,ok.zero,ok.runtime,ok.cover,ok.size⟩

theorem enrich (ok : Frame T.book xs rest n m) : Frame (T.bookWith ready) xs rest n m :=
  ⟨ok.live,ok.scopes,ok.zero,ok.runtime,ok.cover,ok.size⟩

theorem transactWith (ok : Frame (T.bookWith ready) xs rest n m) (before : xs.Perm (old ++ zs))
    (after : ys.Perm (new ++ zs)) (disjoint : T.separate ys) (order : ready ys)
    (operation : T.separate old →
      Rule γ p s m (T.bundle γ old) k vs (T.effect old new ys m rest cost γ e)) :
    Rule γ p s m ((T.bookWith ready).resources γ xs) k vs (result (T.bookWith ready) ys rest (n+cost) γ e) := by
  have inspect : heap γ m ∗ T.packedWith ready γ xs ⊢ ⌜T.separate xs⌝ := by
    iintro ⟨-,H⟩
    ihave ⟨%facts,-⟩ := separateWith $$ H
    ipureintro
    exact facts
  apply Rule.inspect inspect
  intro sep
  have separated := arrange sep before
  have pairwise := before.pairwise_iff (fun {_ _} => T.symm.symm _ _) |>.mp sep
  have active := operation (List.pairwise_append.mp pairwise).1
  refine Rule.consequence (active.frame (T.bundle γ zs)) ?_ ?_
  · iintro H
    ihave ⟨-,B⟩ := separateWith $$ H
    iapply (perm before).trans split $$ B
  intro exit out ev
  unfold effect result
  iintro ⟨⟨%facts,N⟩,Z⟩
  obtain ⟨rfl,rfl,scope,runtime,patch⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,enrich ((forget ok).update before after separated scope runtime patch)⟩
  dsimp only [bookWith]
  iapply join.trans ((perm after.symm).trans (packWith disjoint order)) $$ [$N $Z]

theorem transact (ok : Frame T.book xs rest n m) (before : xs.Perm (old ++ zs))
    (after : ys.Perm (new ++ zs)) (disjoint : T.separate ys) (order : T.ordered ys)
    (operation : T.separate old →
      Rule γ p s m (T.bundle γ old) k vs (T.effect old new ys m rest cost γ e)) :
    Rule γ p s m (T.book.resources γ xs) k vs (result T.book ys rest (n+cost) γ e) :=
  transactWith (T := T) (ready := T.ordered) ok before after disjoint order operation

end Table

end Theseus.Framework.Automatic
