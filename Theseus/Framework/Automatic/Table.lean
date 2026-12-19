import Theseus.Framework.Automatic.Edit
import Theseus.Framework.Automatic.Finish

/-! A lexical ledger for mixed scalar and class objects. Each item
describes its visible binding and private footprint. The proof checks
the explicit destruction obligations derived by Memory.interleaveExits,
so an omitted or wrongly ordered exit cannot justify a cleanup. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Table (α : Type) where
  id : α → String
  root : α → Nat
  owned : α → List Nat
  dtor : α → Option String
  resource : GName → α → Assertion
  valid : Memory → α → Prop
  cost : α → Nat
  contains : ∀ a, root a ∈ owned a
  active : ∀ {m a}, valid m a → ∃ b, m.blocks[root a]? = some (some b) ∧ b.phase = .live
  present : ∀ {m a j}, valid m a → j ∈ owned a → ∃ b, m.blocks[j]? = some (some b)
  keep : ∀ {m out a}, valid m a → (∀ j ∈ owned a, out.blocks[j]? = m.blocks[j]?) →
    out.blocks[0]? = some none → out.constantFloor = none → valid out a

variable {α : Type} {T : Table α} {p : Program} {m mid out : Memory} {rest : List Scope}
  {xs ys zs : List α} {n j : Nat} {a b : α} {γ : GName} {k : Code} {vs : Stack}

namespace Table

def loc (T : Table α) (a : α) : Addr := ⟨T.root a,0⟩

def pending (T : Table α) (a : α) : Option (String × Value) :=
  (T.dtor a).map (fun d => (d,.loc (T.loc a)))

def scope (T : Table α) (xs : List α) : Scope :=
  {names := xs.map fun a => (T.id a,T.loc a)
   owned := xs.map T.root
   exits := xs.filterMap T.pending}

def entry (T : Table α) (a : α) : String × Value :=
  ((T.dtor a).getD "",.loc (T.loc a))

def ordered (T : Table α) (xs : List α) : Prop :=
  Memory.interleaveExits (T.scope xs).owned (T.scope xs).exits = xs.map T.entry

def apart (T : Table α) (a b : α) : Prop :=
  ∀ j ∈ T.owned a, j ∉ T.owned b

instance (a b : α) : Decidable (T.apart a b) := by unfold apart; infer_instance

def separate (T : Table α) (xs : List α) := xs.Pairwise T.apart

instance (xs : List α) : Decidable (T.separate xs) := by unfold separate; infer_instance

theorem symm : Std.Symm T.apart :=
  ⟨fun _ _ h j p q => h j q p⟩

def bundle (T : Table α) (γ : GName) : List α → Assertion
  | [] => iprop(emp)
  | a::xs => iprop(T.resource γ a ∗ bundle T γ xs)

def packed (T : Table α) (γ : GName) (xs : List α) : Assertion :=
  match xs with
  | [] => iprop(emp)
  | _::_ => iprop(⌜T.separate xs ∧ T.ordered xs⌝ ∗ T.bundle γ xs)

def book (T : Table α) : Ledger α where
  valid := T.valid
  support a j := j ∈ T.owned a
  scope := T.scope
  resources := T.packed
  blank := rfl
  unit _ := rfl
  bound := fun h ha => by
    obtain ⟨_,present⟩ := T.present h ha
    exact (Array.getElem?_eq_some_iff.mp present).choose
  present := T.present
  preserve := T.keep

theorem unpack : T.packed γ xs ⊢ ⌜T.separate xs ∧ T.ordered xs⌝ ∗ T.bundle γ xs := by
  cases xs with
  | nil =>
    simp only [packed,bundle]
    iintro _
    iframe
    ipureintro
    exact ⟨.nil,rfl⟩
  | cons => exact .rfl

theorem pack (disjoint : T.separate xs) (order : T.ordered xs) :
    T.bundle γ xs ⊢ T.packed γ xs := by
  cases xs with
  | nil => exact .rfl
  | cons =>
    rw [packed]
    iintro B
    iframe B
    ipureintro
    exact ⟨disjoint,order⟩

theorem perm (permutation : xs.Perm ys) : T.bundle γ xs ⊢ T.bundle γ ys := by
  induction permutation with
  | nil => exact .rfl
  | cons _ _ ih => exact sep_mono_right ih
  | swap =>
    simp only [bundle]
    iintro ⟨A,B,C⟩
    iframe
  | trans _ _ ih ih' => exact ih.trans ih'

theorem arrange (disjoint : T.separate xs) (permutation : xs.Perm (ys ++ zs)) :
    Separate T.book ys zs := by
  have sep := permutation.pairwise_iff (fun {_ _} => T.symm.symm _ _) |>.mp disjoint
  have split := (List.pairwise_append.mp sep).2.2
  rintro j ⟨a,ha,wa⟩ ⟨b,hb,wb⟩
  exact split a ha b hb j wa wb

theorem extract (permutation : xs.Perm (a::ys)) (ok : Frame T.book xs rest n m) :
    T.valid m a := ok.live a (permutation.mem_iff.mpr (.head _))

theorem lookup {id : String} (ok : Frame T.book xs rest n m)
    (bound : (T.scope xs).names.lookup id = some (T.loc a)) :
    m.lookup id = .ok (.loc (T.loc a)) := by
  simp [Memory.lookup,ok.scopes,book,bound,Pure.pure,Except.pure]

theorem binding {id : String} {ws : List α}
    (cut : Edit T.id id a b xs ys zs ws) :
    (T.scope xs).names.lookup id = some (T.loc a) := by
  induction cut with
  | here hit => simp [scope,hit]
  | there miss _ ih =>
    simp only [scope,List.map_cons,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm miss)]
    exact ih

theorem accessed {id : String} {ws : List α}
    (ok : Frame T.book xs rest n m) (cut : Edit T.id id a b xs ys zs ws) :
    m.lookup id = .ok (.loc (T.loc a)) := lookup ok (binding cut)

end Table

end Theseus.Framework.Automatic
