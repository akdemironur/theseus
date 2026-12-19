import Theseus.Library.Dynamic.ClientSyntax
import Theseus.Library.Dynamic.Array
import Theseus.Library.Dynamic.Ownership
import Theseus.Library.Reverse.ClientRules

/-! Initialization and borrowing in a client of dynamically allocated arrays.
The allocation ticket and automatic pointer stay outside the reverse call. -/

noncomputable section
namespace Theseus.Library.Dynamic.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
open Reverse.Client (atom site code result eval_atom eval_plus invoke_expr)
local bi (IProp CppGF)

def base : Addr := ⟨2,0⟩

namespace Layout
variable (d : Layout)
def temporary : Block :=
  {storage := .auto, phase := .reserved, localDecl := some d.dataId, ty := some (.ptr .int),
   size := 1, fill := .uninit, cells := ∅}

def pointer : Block :=
  {d.temporary with phase := .live, cells := d.temporary.cells.insert 0 (.ptr base)}

def pending := (site d.dataId).install d.temporary
def localOnly := (site d.dataId).install d.pointer
def ready (xs : List Int) := install d.localOnly (array xs.length xs)
def scope : Scope := {names := [(d.dataId,⟨1,0⟩)], owned := [1]}
end Layout

def localPtr (γ : GName) := iprop(owner γ 1 .auto (.ptr .int) 1 ∗
  region γ ⟨1,0⟩ 0 (.ptr .int) [.ptr base])

def held (γ : GName) (n : Nat) := iprop(owner γ 2 (.dynamic true) .int n ∗ localPtr γ)

structure Context (d : Layout) (n : Nat) (m : Memory) : Prop where
  scopes : m.scopes = [d.scope,{}]
  pointer : m.blocks[1]? = some (some d.pointer)
  buffer : ∃ b, Allocation m 2 b (.dynamic true) .int n ∧ Plain b
  complete : ∀ j : Nat, ∀ b, m.blocks[j]? = some (some b) → j = 1 ∨ j = 2

variable {d : Layout} {m out : Memory} {p : Program} {xs left right : List Int} {n : Nat}
  {γ : GName} {index : Nat} {answer : Int} {fn : String} {k : Code} {post : Post}

theorem execute (bound : xs.length ≤ 2147483647) (fits : ∀ z ∈ xs, Fits z) :
    Exec p (d.beginArray xs) ({} : Memory).enter (d.ready xs) := by
  have alloc : Eval p (d.init xs) d.pending (.ptr base)
      (install d.pending (array xs.length xs)) := by
    refine new_array rfl (eval_atom (by unfold Fits; omega)) rfl
      (Clauses.literals _ _ fits) (Nat.le_refl _) ?_ (by change 2 ≠ 0; decide) (by change 2 < 2^31; decide) (by omega)
    exact ⟨d.scope,[{}],rfl,by change 2 ∉ [1]; decide⟩
  intro k vs
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (d.init xs) ::
    .initLocal (d.init xs).info d.data ⟨1,0⟩ :: k) vs d.pending) rfl rfl ?_
  exact (alloc _ _).trans (Segment.one rfl rfl)

theorem allocated (d : Layout) (xs : List Int) :
    Allocated d.localOnly (d.ready xs) true xs.length (some xs) := by
  simpa [values,Layout.ready] using
    array_allocated (m := d.localOnly) (Nat.le_refl xs.length) (by change 2 ≠ 0; decide) rfl

theorem ready (d : Layout) (xs : List Int) : Context d xs.length (d.ready xs) := by
  obtain ⟨b,_,a,plain,_⟩ := (allocated d xs).storage
  refine ⟨rfl,rfl,⟨b,a,plain⟩,?_⟩
  intro j b hb
  have lt : j < 3 := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases zero : j = 0
  · subst j; cases hb
  · omega

theorem issue :
    heap γ {} ⊢ |==> (heap γ (d.ready xs) ∗ slice γ base 0 xs ∗ held γ xs.length) := by
  have ptr : heap γ {} ⊢ |==> (heap γ d.localOnly ∗ localPtr γ) := by
    refine fresh_region (b := d.pointer) (vs := [.ptr base]) rfl
      ⟨Nat.one_ne_zero,rfl,rfl,rfl,rfl⟩ ?_ ((site d.dataId).old _) rfl
    rintro (_|i) x hx
    · simp at hx
      subst x
      exact ⟨Nat.one_ne_zero,rfl,by change 0 < 1; decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
    · simp at hx
  have buf : heap γ d.localOnly ⊢ |==> (heap γ (d.ready xs) ∗
      owner γ 2 (.dynamic true) .int xs.length ∗ slice γ base 0 xs) :=
    (allocated d xs).issue
  iintro W
  imod ptr $$ W with ⟨W,P⟩
  imod buf $$ W with ⟨W,O,S⟩
  imodintro
  unfold held
  iframe

theorem Context.runtime (h : Context d n m) : m.constantFloor = none := by
  simp [Memory.constantFloor,h.scopes,Layout.scope]

theorem Context.range (h : Context d n m) : Range m base n := by
  obtain ⟨b,a,plain⟩ := h.buffer
  exact ⟨a.nz,⟨b,a.present,a.ty,plain.elements,by simp [base,a.extent]⟩,h.runtime⟩

theorem eval_ptr {line col : Nat} (ptr : m.blocks[1]? = some (some d.pointer))
    (name : m.lookup d.dataId = .ok (.loc ⟨1,0⟩)) (rt : m.constantFloor = none) :
    Eval p (d.ptr line col) m (.ptr base) m := by
  have slot : Slot m ⟨1,0⟩ d.pointer 0 (.ptr .int) .live (.ptr base) :=
    ⟨Nat.one_ne_zero,ptr,by change 0 < 1; decide,rfl,rfl,rfl,rfl,trivial,rt⟩
  exact eval_read (Eval.var name) slot (by intro eq; cases eq)

theorem Context.offset {start : Nat} (h : Context d n m)
    (le : start ≤ n) (fits : start ≤ 2147483647) :
    Eval p (d.offset start) m (.ptr ⟨2,start⟩) m := by
  have name : m.lookup d.dataId = .ok (.loc ⟨1,0⟩) := by
    simp [Memory.lookup,h.scopes,Layout.scope,Pure.pure,Except.pure]
  exact eval_plus (eval_ptr h.pointer name h.runtime) h.range le fits

theorem Context.restored {i count : Nat} (h : Context d n m)
    (r : Reverse.Restored m out ⟨2,i⟩ count) : Context d n out := by
  have ptr := r.other 1 (Array.getElem?_eq_some_iff.mp h.pointer).choose
    (by change 1 ≠ 2; decide)
  obtain ⟨b,a,plain⟩ := h.buffer
  obtain ⟨cells,hb⟩ := r.buffer b a.present
  refine ⟨r.scopes.trans h.scopes,ptr.trans h.pointer,
    ⟨_,⟨a.nz,hb,a.storage,a.ty,a.extent⟩,plain.update cells⟩,?_⟩
  intro j c hc
  by_cases ne : j = 2
  · exact .inr ne
  by_cases old : j < m.blocks.size
  · exact h.complete _ _ ((r.other j old ne).symm.trans hc)
  have lt := (Array.getElem?_eq_some_iff.mp hc).choose
  simp [r.retired j (Nat.le_of_not_lt old) lt] at hc

theorem start {ss : List Stmt}
    (entry : initial p = .live [.exec (.block (d.beginArray xs :: ss)),.endCall "main" .int] [] {})
    (bound : xs.length ≤ 2147483647) (fits : ∀ z ∈ xs, Fits z)
    (next : ∀ γ, iprop(heap γ (d.ready xs) ∗ slice γ base 0 xs ∗ held γ xs.length ⊢
      wp p (.live (code ss) [] (d.ready xs)) [] (result answer))) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  apply To.wp Arguments.block
  apply To.wp (execute (p := p) (d := d) bound fits (code ss) [])
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans ?_ wp_update
  iintro W
  imod issue (d := d) (xs := xs) $$ W with H
  imodintro
  unfold result at next
  iapply next γ $$ H

theorem invoke (spec : Reverse.Spec p fn) (bound : (left ++ xs ++ right).length ≤ 2147483647)
    (next : ∀ out, Context d (left ++ xs.reverse ++ right).length out →
      out.blocks.size < 2^31 →
      iprop(heap γ out ∗ slice γ base 0 (left ++ xs.reverse ++ right) ∗
        held γ (left ++ xs.reverse ++ right).length ⊢ wp p (.live k [] out) [] post)) :
    heap γ (d.ready (left ++ xs ++ right)) ∗
      slice γ base 0 (left ++ xs ++ right) ∗ held γ (left ++ xs ++ right).length ⊢
      wp p (.live (.exec (d.invoke fn left.length xs.length) :: k) []
        (d.ready (left ++ xs ++ right))) [] post := by
  have h := ready d (left ++ xs ++ right)
  have size : (d.ready (left ++ xs ++ right)).blocks.size = 3 := rfl
  have enough : (d.ready (left ++ xs ++ right)).blocks.size + Reverse.cost xs.length < 2^31 := by
    simp only [List.length_append] at bound
    unfold Reverse.cost
    omega
  have len : (left ++ xs.reverse ++ right).length = (left ++ xs ++ right).length := by simp
  rw [len] at next
  have le : left.length + xs.length ≤ (left ++ xs ++ right).length := by simp
  have r : Range (d.ready (left ++ xs ++ right)) ⟨2,left.length⟩ xs.length := by
    simpa [base,advance] using h.range.sub le
  refine invoke_expr spec (h.offset (by omega) (by omega))
    (eval_atom (by unfold Fits; omega)) r (by omega) (Nat.le_of_lt enough) ?_
  intro out restored
  exact next out (h.restored restored) (by rw [restored.size]; exact enough)

end Theseus.Library.Dynamic.Client
