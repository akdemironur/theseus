import Theseus.Library.Reverse.ClientArray
import Theseus.Logic.ArrayOwnership

/-! Automatic pointer arrays with expression initializers. Each
initializer may look up earlier declarations under the new array's
binding. Values may alias. All storage and suffix transitions are
checked in order, including the empty suffix. -/
namespace Theseus.Logic.Indexed.Automatic.Pointers
open Site

def initialized : Nat → Map → List Addr → Map
  | _, cells, [] => cells
  | j, cells, x :: xs => initialized (j+1) (cells.insert j (.ptr x)) xs

def active (t : Ty) (n : Nat) (cells : Map) : Block :=
  {storage := .auto, ty := some (.ptr t), size := n, fill := .ptr .null,
   cells := cells.filter (fun i _ => i < n)}

def result (t : Ty) (xs : List Addr) := active t xs.length (initialized 0 ∅ xs)
def after (s : Site) (t : Ty) (xs : List Addr) := s.install (result t xs)

def statement (id loc : String) (t : Ty) (es : List Expr) : Stmt :=
  let u := Ty.array (.ptr t) es.length
  .seq [.arrayDecl ⟨id,u,false⟩ (.initList ⟨u,.prvalue,loc⟩ es)]

def Clauses (p : Program) (s : Site) (es : List Expr) (xs : List Addr) :=
  List.Forall₂ (fun e x => ∀ b, Eval p e (s.install b) (.ptr x) (s.install b)) es xs

variable {s : Site} {x : Addr} {xs : List Addr} {es : List Expr} {p : Program}
  {cells : Map} {j n i : Nat} {t : Ty} {loc : String}

theorem store (nz : s.blocks.size ≠ 0) (lt : j < n) :
    (s.install (building n j cells (.ptr t))).initItem ⟨s.blocks.size,j⟩ (.ptr x) =
      .ok (s.install (building n (j+1) (cells.insert j (.ptr x)) (.ptr t))) := by
  rw [Memory.initItem_prefix (k := j) nz (s.present _) lt rfl,ite_eq_left rfl]
  simp [install,building,Array.setIfInBounds,Array.set_push]

theorem finish (nz : s.blocks.size ≠ 0) :
    (s.install (building n n cells (.ptr t))).fillScalarTail s.addr n (.ptr .null) =
      .ok (s.install (active t n cells)) := by
  simp [Memory.fillScalarTail,Memory.storageAt,addr,nz,building,
    Bind.bind,Except.bind,Pure.pure,Except.pure,active,install,
    Array.setIfInBounds,Array.set_push]

theorem items (nz : s.blocks.size ≠ 0) (args : Clauses p s es xs) (len : j + xs.length = n)
    (info : Info) (k : Code) (vs : Stack) :
    To p (.live (scalarItems info s.addr (.ptr t) j es k) vs
      (s.install (building n j cells (.ptr t))))
      (.live k vs (s.install (active t n (initialized j cells xs)))) := by
  induction args generalizing j cells with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst j
    refine Segment.one ?_ rfl
    change [finishTail info s.addr n (.ptr .null) k vs
      (s.install (building n n cells (.ptr t)))] = _
    rw [finishTail,finish nz]
    rfl
  | @cons e x es xs eval rest ih =>
    let tail := scalarItems info s.addr (.ptr t) (j+1) es k
    refine (eval (building n j cells (.ptr t)) (.storeItem e.info ⟨s.blocks.size,j⟩ :: tail) vs).trans ?_
    refine To.step (u := .live tail vs (s.install
      (building n (j+1) (cells.insert j (.ptr x)) (.ptr t)))) ?_ rfl ?_
    · change [storeItem e.info ⟨s.blocks.size,j⟩ tail (.ptr x :: vs)
        (s.install (building n j cells (.ptr t)))] = _
      have lt : j < n := by simp at len; omega
      simp [storeItem,pop,store nz lt,Bind.bind,Except.bind,checked]
      rfl
    · exact ih (by simp at len; omega)

theorem ty_self (t : Ty) : (t == t) = true := by
  induction t with
  | ptr _ ih => exact ih
  | array t n ih => change (t == t && n == n) = true; simp [ih]
  | record name => change (name == name) = true; simp
  | _ => rfl

theorem execute (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2^31)
    (size : xs.length < 2^32) (positive : 0 < xs.length) (args : Clauses p s es xs) :
    Exec p (statement s.id loc t es) s.before (after s t xs) := by
  intro k vs
  let i : Info := ⟨.array (.ptr t) xs.length,.prvalue,loc⟩
  let d : Param := ⟨s.id,i.ty,false⟩
  let e : Expr := .initList i es
  let tail := Instr.push (.loc s.addr) :: .drop :: k
  have length := List.Forall₂.length_eq args
  unfold statement
  rw [length]
  refine To.step (u := .live (.exec (.arrayDecl d e) :: k) vs s.before) rfl rfl ?_
  refine To.step (u := .live (scalarItems i s.addr (.ptr t) 0 es tail) vs
    (s.install (building xs.length 0 ∅ (.ptr t)))) ?_ rfl ?_
  · change [declareArray p d e k vs s.before] = _
    have decl : scalarReservation s.before d =
        .ok (s.install (building xs.length 0 ∅ (.ptr t)),s.addr) := by
      simp [scalarReservation,localScalarArray,d,i,Memory.scalarElement,positive]
      exact typed_reserve room size
    apply congrArg (fun x => [x])
    apply arrayDeclaration_iff.mp
    exact .direct (by simp [e]) (.ready rfl rfl positive (ty_self _)
      (.scalar (by simp [length]) decl (scalarItems_iff.mpr rfl)))
  · refine (items nz args (Nat.zero_add _) i tail vs).trans ?_
    refine To.step (u := .live (.drop :: k) (.loc s.addr :: vs) (after s t xs)) rfl rfl ?_
    exact Segment.one rfl rfl

theorem before_index (lt : i < j) : (initialized j cells xs)[i]? = cells[i]? := by
  induction xs generalizing j cells with
  | nil => rfl
  | cons x xs ih =>
    rw [initialized,ih (by omega)]
    simp [Std.TreeMap.getElem?_insert,Nat.ne_of_gt lt]

theorem at_index (h : xs[i]? = some x) :
    (initialized j cells xs)[j+i]? = some (.ptr x) := by
  induction xs generalizing j cells i with
  | nil => simp at h
  | cons y ys ih =>
    rw [initialized]
    cases i with
    | zero =>
      simp at h
      change (initialized (j+1) (cells.insert j (.ptr y)) ys)[j]? = _
      rw [before_index (j := j+1) (i := j) (by omega)]
      simp [h]
    | succ i =>
      rw [show j + i.succ = j + 1 + i by omega]
      exact ih h

theorem slot (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none)
    (h : xs[i]? = some x) :
    Slot (after s t xs) ⟨s.blocks.size,i⟩ (result t xs) 0 (.ptr t) .live (.ptr x) := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  refine ⟨nz,s.present _,lt,rfl,rfl,rfl,?_,trivial,runtime⟩
  have value := at_index (j := 0) (cells := ∅) h
  simp only [Nat.zero_add] at value
  simp [result,active,Std.TreeMap.getD_filter',value,lt,Option.filter]

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

theorem issue {γ : GName} (nz : s.blocks.size ≠ 0) (rt : s.before.constantFloor = none) :
    heap γ s.before ⊢ |==> (heap γ (after s t xs) ∗
      owner γ s.blocks.size .auto (.ptr t) xs.length ∗
      region γ s.addr 0 (.ptr t) (xs.map Value.ptr)) := by
  have alloc : Allocation (after s t xs) s.blocks.size (result t xs) .auto (.ptr t)
      (xs.map Value.ptr).length := by
    rw [List.length_map]
    exact ⟨nz,s.present _,rfl,rfl,rfl⟩
  have contents : ∀ i v, (xs.map Value.ptr)[i]? = some v →
      Slot (after s t xs) ⟨s.blocks.size,i⟩ (result t xs) 0 (.ptr t) .live v := by
    intro i v elem
    rw [List.getElem?_map] at elem
    obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp elem
    exact slot nz rt h
  simpa only [List.length_map,Site.addr] using
    fresh_region (γ := γ) (m := s.before) (by simp [before]) alloc contents (s.old _) rt

end
end Theseus.Logic.Indexed.Automatic.Pointers
