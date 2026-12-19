import Iris.Instances.Lib.GhostMap
import Iris.Std.HeapInstances
import Theseus.Logic.Int

/-! Each block has one allocation key and a distinct key per element.
A single Iris map underlies both scalar and indexed rules. Generation,
phase and type belong in the payload so changing any of them never
creates another permission for the same storage. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI Iris.Std Iris.Std.LawfulPartialMap
local stepindex Nat

abbrev Key := Nat × Nat
scoped instance : Ord Key := lexOrd
def cellKey (a : Addr) : Key := (a.block, a.index + 1)
def ownerKey (j : Nat) : Key := (j, 0)

inductive Entry where
  | cell (gen : Nat) (ty : Ty) (phase : Phase) (v : Value)
  | owner (kind : Storage) (ty : Ty) (size : Nat)

abbrev Map := fun V => _root_.Std.ExtTreeMap Key V compare
abbrev Cells := Map Entry
def CppGF : BundledGFunctors.{0,0,0} := fun _ =>
  ⟨constOF (HeapView Key (Agree (DiscreteO Entry)) Map)⟩

instance : GhostMapG CppGF Key Entry Map where
  elem := { τ := 0, transp := by unfold CppGF; rfl }

abbrev Assertion := IProp CppGF
local bi (IProp CppGF)

/-- The predicate specifies which physical facts justify the entries in
this particular authority. The issued set may omit arbitrary keys. -/
abbrev Facts := Key → Entry → Prop
def ModelsMap (P : Facts) (σ : Cells) : Prop :=
  ∀ k e, PartialMap.get? σ k = some e → P k e

def inventory (γ : GName) (P : Facts) : Assertion := iprop(
  ∃ σ : Cells, ⌜ModelsMap P σ⌝ ∗ (γ ↪●MAP σ))

def ticket (γ : GName) (k : Key) (e : Entry) : Assertion := iprop(γ ↪◯MAP[k] e)

variable {γ : GName} {k : Key} {e e' : Entry} {P Q : Facts}

theorem ticket.exclusive : ticket γ k e ∗ ticket γ k e' ⊢ False := by
  unfold ticket
  iintro ⟨H,G⟩
  ihave %hne := ghost_map_elem_ne $$ H G
  exact (hne rfl).elim

theorem inventory.allocate (P : Facts) : ⊢ |==> ∃ γ, inventory γ P := by
  imod ghost_map_alloc_empty (K := Key) (V := Entry) (H := Map)
    (GF := CppGF) with ⟨%γ,H⟩
  imodintro
  iexists γ
  unfold inventory
  iexists (∅ : Cells)
  iframe
  ipureintro
  intro j x h
  rw [get?_empty] at h
  contradiction

theorem inventory.lookup : inventory γ P ∗ ticket γ k e ⊢ ⌜P k e⌝ := by
  unfold inventory ticket
  iintro ⟨⟨%σ,%ok,H⟩,F⟩
  ihave %entry := ghost_map_lookup $$ H F
  ipureintro
  exact ok _ _ entry

theorem inventory.map (tr : ∀ j x, P j x → Q j x) :
    inventory γ P ⊢ inventory γ Q := by
  unfold inventory
  iintro ⟨%σ,%ok,H⟩
  iexists σ
  iframe
  ipureintro
  exact fun j x h => tr j x (ok _ _ h)

def ExceptKey (k : Key) (P Q : Facts) : Prop :=
  ∀ j x, k ≠ j → P j x → Q j x

theorem ModelsMap.replace {σ : Cells} (h : ModelsMap P σ)
    (tr : ExceptKey k P Q) (new : Q k e) :
    ModelsMap Q (Iris.Std.insert σ k e) := by
  intro j x eq
  by_cases same : k = j
  · subst j
    rw [get?_insert_eq rfl] at eq
    cases Option.some.inj eq
    exact new
  · rw [get?_insert_ne same] at eq
    exact tr j x same (h _ _ eq)

theorem inventory.issue (free : ∀ x, ¬P k x) (tr : ExceptKey k P Q) (new : Q k e) :
    inventory γ P ⊢ |==> (inventory γ Q ∗ ticket γ k e) := by
  unfold inventory ticket
  iintro ⟨%σ,%ok,H⟩
  have empty : PartialMap.get? σ k = none := by
    cases eq : PartialMap.get? σ k with
    | none => rfl
    | some x => exact (free x (ok _ _ eq)).elim
  imod ghost_map_insert k e empty $$ H with ⟨H,F⟩
  imodintro
  iframe F
  iexists (Iris.Std.insert σ k e)
  iframe; ipureintro
  exact ok.replace tr new

theorem inventory.update (tr : ExceptKey k P Q) (new : Q k e') :
    inventory γ P ∗ ticket γ k e ⊢ |==> (inventory γ Q ∗ ticket γ k e') := by
  unfold inventory ticket
  iintro ⟨⟨%σ,%ok,H⟩,F⟩
  imod ghost_map_update e' $$ H F with ⟨H,F⟩
  imodintro
  iframe F
  iexists (Iris.Std.insert σ k e')
  iframe; ipureintro
  exact ok.replace tr new

theorem inventory.retire (tr : ExceptKey k P Q) :
    inventory γ P ∗ ticket γ k e ⊢ |==> inventory γ Q := by
  unfold inventory ticket
  iintro ⟨⟨%σ,%ok,H⟩,F⟩
  imod ghost_map_delete $$ H F with H
  imodintro
  iexists (PartialMap.delete σ k)
  iframe; ipureintro
  intro j x eq
  by_cases same : k = j
  · rw [get?_delete_eq same] at eq
    contradiction
  · rw [get?_delete_ne same] at eq
    exact tr j x same (ok _ _ eq)

end Theseus.Logic
