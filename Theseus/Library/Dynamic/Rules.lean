import Theseus.Library.Dynamic.Bounds
import Theseus.Library.Dynamic.Delete
import Theseus.Library.Dynamic.Ownership
import Theseus.Logic.Changes

/-! Open rules for ordinary int allocation. The pointer expression and
the count or initializer are evaluated without changing the caller's
store. A caller can choose a postcondition and retain any disjoint frame. -/
noncomputable section
namespace Theseus.Library.Dynamic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- Deletable scalar storage with no outstanding dependent objects.
Mutation of cells preserves the descriptor. The ticket is separate. -/
def Simple (m : Memory) (j : Nat) : Prop :=
  m.constantFloor = none ∧ ∃ b, m.blocks[j]? = some (some b) ∧ Plain b

def access (γ : GName) (a : Addr) (n : Nat) : Option (List Int) → Assertion
  | none => region γ a 0 .int (List.replicate n .uninit)
  | some xs => slice γ a 0 xs

def published (γ : GName) (m : Memory) (arr : Bool) (n : Nat)
    (xs : Option (List Int)) : Ensures := fun e out events => iprop(
  ⌜e = .value (.ptr (addr m)) ∧ events = [] ∧ Allocated m out arr n xs⌝ ∗
  owner γ m.blocks.size (.dynamic arr) .int n ∗ access γ (addr m) n xs)

variable {γ : GName} {m out : Memory} {p : Program} {i ai : Info} {e : Expr}
  {es : List Expr} {n t j g : Nat} {arr : Bool} {xs : List Int} {v : Int}
  {init : Option Expr} {k : Code} {vs : Stack} {contents : Option (List Int)}

theorem Allocated.simple (h : Allocated m out arr n contents) : Simple out m.blocks.size := by
  obtain ⟨b,_,a,plain,_⟩ := h.storage
  exact ⟨h.runtime,b,a.present,plain⟩

theorem Simple.transport {cost : Nat} {W : Nat → Prop} (h : Simple m j)
    (change : Changes m out cost W) : Simple out j := by
  obtain ⟨rt,b,hb,plain⟩ := h
  obtain ⟨cells,h'⟩ := change.shape j b hb
  exact ⟨change.runtime rt,_,h',plain.update cells⟩

theorem publish_rule (path : To p (.live (.eval e :: k) vs m)
      (.live k (.ptr (addr m) :: vs) out)) (h : Allocated m out arr n contents) :
    Rule γ p (.live (.eval e :: k) vs m) m iprop(emp) k vs
      (published γ m arr n contents) := by
  refine Rule.lift (exit := .value (.ptr (addr m))) (out := out) path ?_
  unfold published
  have grant : heap γ m ⊢ |==> (heap γ out ∗ owner γ m.blocks.size (.dynamic arr) .int n ∗
      access γ (addr m) n contents) := by
    cases contents with
    | none => exact h.issue_uninit
    | some _ => exact h.issue
  iintro ⟨H,-⟩
  imod grant $$ H with ⟨H,O,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h⟩

theorem new_scalar_rule (type : i.ty = .ptr .int) (arg : Eval p e m (.num v) m)
    (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (room : m.blocks.size < 2^31) :
    Expression γ p (.newObj i none (some e)) m iprop(emp) (published γ m false 1 (some [v])) :=
  fun k vs => publish_rule (new_scalar type arg room k vs) (scalar_allocated v nz rt)

theorem new_scalar_uninit_rule (type : i.ty = .ptr .int) (nz : m.blocks.size ≠ 0)
    (rt : m.constantFloor = none) (room : m.blocks.size < 2^31) :
    Expression γ p (.newObj i none none) m iprop(emp) (published γ m false 1 none) :=
  fun k vs => publish_rule (new_scalar_uninit type room k vs) (uninit_allocated false 1 nz rt)

theorem new_uninit_rule (type : i.ty = .ptr .int) (bound : Eval p e m (.num n) m)
    (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size < 2^31) (size : n < 2^32) (normal : Normal k) :
    Rule γ p (.live (.eval (.newObj i (some e) none) :: k) vs m) m iprop(emp) k vs
      (published γ m true n none) :=
  publish_rule (new_uninit type bound room size normal) (uninit_allocated true n nz rt)

theorem new_array_rule (type : i.ty = .ptr .int) (bound : Eval p e m (.num n) m)
    (elem : ai.ty = .array .int t) (clauses : Clauses p es xs) (space : xs.length ≤ n)
    (scope : Scoped m) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size < 2^31) (size : n < 2^32) :
    Expression γ p (.newObj i (some e) (some (.initList ai es))) m iprop(emp)
      (published γ m true n (some (values n xs))) :=
  fun k vs => publish_rule (new_array type bound elem clauses space scope nz room size k vs)
    (array_allocated space nz rt)

def freed (m : Memory) (j : Nat) : Ensures := fun exit out events => iprop(
  ⌜exit = .value .unit ∧ events = [] ∧ out = released m j ∧ out.blocks[j]? = some none⌝)

theorem delete_region_rule {slots : List Value} (ptr : Eval p e m (.ptr ⟨j,0⟩) m)
    (plain : Simple m j) (single : arr = false → slots.length = 1) :
    Expression γ p (.deleteObj i arr e) m
      iprop(owner γ j (.dynamic arr) .int slots.length ∗ region γ ⟨j,0⟩ g .int slots)
      (freed m j) := by
  intro k vs
  have read : heap γ m ∗ owner γ j (.dynamic arr) .int slots.length ∗
      region γ ⟨j,0⟩ g .int slots ⊢ ⌜∃ b, Allocation m j b (.dynamic arr) .int slots.length⌝ := by
    iintro ⟨H,O,-⟩
    iapply owner_agreement $$ [$H $O]
  apply Rule.inspect read
  rintro ⟨b,a⟩
  obtain ⟨rt,c,hc,simple⟩ := plain
  cases Option.some.inj (Option.some.inj (hc.symm.trans a.present))
  refine Rule.lift (exit := .value .unit) (out := released m j)
    (delete ptr a simple single k vs) ?_
  unfold freed
  iintro H
  imod reclaim_region a rt $$ H with H
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,released_at a.present⟩

theorem delete_rule (ptr : Eval p e m (.ptr ⟨j,0⟩) m)
    (plain : Simple m j) (single : arr = false → xs.length = 1) :
    Expression γ p (.deleteObj i arr e) m
      iprop(owner γ j (.dynamic arr) .int xs.length ∗ slice γ ⟨j,0⟩ g xs)
      (freed m j) := by
  simpa only [List.length_map,region.numbers] using delete_region_rule
    (γ := γ) (g := g) (i := i) (arr := arr) (slots := xs.map Value.num)
    ptr plain (by simpa only [List.length_map] using single)

theorem delete_null_rule (ptr : Eval p e m (.ptr .null) m) :
    Expression γ p (.deleteObj i arr e) m iprop(emp)
      (fun exit out events => iprop(⌜exit = .value .unit ∧ out = m ∧ events = []⌝)) := by
  intro k vs
  refine Rule.lift (exit := .value .unit) (out := m) (delete_null ptr k vs) ?_
  iintro ⟨H,-⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem invalid_rule {request : ArrayRequest} (value : Eval p e m (.num v) m)
    (checkedInit : arrayRequest i init = .ok request)
    (short : v < (request.count : Int)) (rt : m.constantFloor = none)
    (room : m.blocks.size < 2^31) (safe : ¬ EscapesCleanup (exception m) k) :
    Rule γ p (.live (.eval (.newObj i (some e) init) :: k) vs m) m iprop(emp) k vs
      (fun exit out events => iprop(⌜exit = .raised (exception m) ∧ events = [] ∧
        out = install m exceptionBlock ∧ out.blocks[m.blocks.size]? = some (some exceptionBlock)⌝)) := by
  refine Rule.lift (exit := .raised (exception m)) (out := install m exceptionBlock)
    (invalid_throws value checkedInit short rt room safe) ?_
  have tr : heap γ m ⊢ heap γ (install m exceptionBlock) := by
    refine heap.transport (out := install m exceptionBlock) ?_ rt
    intro j b hb
    have lt := (Array.getElem?_eq_some_iff.mp hb).choose
    simp [install,Array.getElem?_push,Nat.ne_of_lt lt,hb]
  iintro ⟨H,-⟩
  imodintro
  ihave H := tr $$ H
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,installed _ _⟩

end Theseus.Library.Dynamic
