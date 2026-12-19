import Theseus.Library.Reverse.ClientArray
import Theseus.Logic.ArrayOwnership
import Theseus.Logic.ReturnRules

/-! Automatic declarations used by FIFO callers. These rules quantify over
the enclosing scope and all earlier allocations, in particular the order of
the queue and its output parameter. -/

noncomputable section
namespace Theseus.Logic.Indexed.Automatic.Site
open Iris Iris.BI
local bi (IProp CppGF)

def zeros (id loc : String) (n : Nat) : Stmt :=
  .seq [.arrayDecl ⟨id, .array .int n, false⟩ (.initList ⟨.array .int n, .prvalue, loc⟩ [])]

def localInt (id loc : String) (z : Int) : Stmt :=
  .seq [.decl ⟨id,.int,false⟩ (.lit ⟨.int,.prvalue,loc⟩ z)]

def reservedInt (s : Site) : Block :=
  {storage := .auto, phase := .reserved, localDecl := some s.id, ty := some .int,
   size := 1, fill := .uninit, cells := ∅}

def liveInt (s : Site) (z : Int) : Block :=
  {s.reservedInt with phase := .live, cells := s.reservedInt.cells.insert 0 (.num z)}

variable {s : Site} {n : Nat} {loc : String} {z : Int} {p : Program} {γ : GName}

theorem zeroFill (nz : s.blocks.size ≠ 0) :
    (s.install (building n 0 ∅)).fillScalarTail s.addr 0 (.num 0) =
      .ok (s.install (active n ∅)) := by
  simp [Memory.fillScalarTail, Memory.storageAt, addr, nz, building,
    Bind.bind, Except.bind, Pure.pure, Except.pure, active, install,
    Array.setIfInBounds, Array.set_push]
  rfl

theorem declareZeros (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2^31)
    (size : n < 2^32) (positive : 0 < n) :
    Exec p (zeros s.id loc n) s.before (s.install (active n ∅)) := by
  intro k vs
  let i : Info := ⟨.array .int n, .prvalue, loc⟩
  let d : Param := ⟨s.id, i.ty, false⟩
  let e : Expr := .initList i []
  let tail := Instr.push (.loc s.addr) :: .drop :: k
  refine To.step (u := .live (.exec (.arrayDecl d e) :: k) vs s.before) rfl rfl ?_
  refine To.step (u := .live (scalarItems i s.addr .int 0 [] tail) vs
    (s.install (building n 0 ∅))) ?_ rfl ?_
  · change [declareArray p d e k vs s.before] = _
    have same : (i.ty == d.ty) = true := by
      change (n == n) = true
      simp
    have decl : scalarReservation s.before d =
        .ok (s.install (building n 0 ∅), s.addr) := by
      simp [scalarReservation,localScalarArray,d,i,Memory.scalarElement,positive]
      exact reserve room size
    apply congrArg (fun x => [x])
    apply arrayDeclaration_iff.mp
    exact .direct (by simp [e]) (.ready rfl rfl positive same
      (.scalar (by simp) decl (scalarItems_iff.mpr rfl)))
  · refine To.step (u := .live tail vs (s.install (active n ∅))) ?_ rfl ?_
    · change [finishTail i s.addr 0 (.num 0) tail vs (s.install (building n 0 ∅))] = _
      rw [finishTail, zeroFill nz]
    refine To.step (u := .live (.drop :: k) (.loc s.addr :: vs) (s.install (active n ∅))) rfl rfl ?_
    exact Segment.one rfl rfl

theorem zeroIssue (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
    heap γ s.before ⊢ |==> (heap γ (s.install (active n ∅)) ∗
      owner γ s.blocks.size .auto .int n ∗ slice γ s.addr 0 (List.replicate n 0)) := by
  have alloc : Allocation (s.install (active n ∅)) s.blocks.size (active n ∅) .auto .int
      (List.replicate n (0:Int)).length :=
    ⟨nz,s.present _,rfl,rfl,(List.length_replicate ..).symm⟩
  have issue := fresh_array (γ := γ) (m := s.before) (xs := List.replicate n 0) (g := 0)
    (by simp [before]) alloc (fun i x h => by
      have lt : i < n := by simpa using (List.getElem?_eq_some_iff.mp h).choose
      simp [lt] at h
      subst x
      exact ⟨nz,s.present _,lt,rfl,rfl,rfl,by simp [active,Std.TreeMap.getD_filter'],trivial,runtime⟩)
    (s.old _) runtime
  rw [List.length_replicate] at issue
  exact issue

theorem declareInt (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2^31)
    (fits : Fits z) : Exec p (localInt s.id loc z) s.before (s.install (s.liveInt z)) := by
  intro k vs
  refine Arguments.seq.trans (Arguments.declLit (mid := s.install s.reservedInt) (a := s.addr) ?_ ?_)
  · have small : ¬2147483648 ≤ s.blocks.size := Nat.not_le_of_lt room
    simp [Memory.reserveLocal,Memory.reserve,before,small]
    rfl
  · rw [literal_int _ fits]
    simp [Memory.initScalar, Memory.element, Memory.storageAt, addr, nz, reservedInt,
      Bind.bind, Except.bind, Pure.pure, Except.pure, install, liveInt,
      Array.setIfInBounds, Array.set_push]

theorem intIssue (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
    heap γ s.before ⊢ |==> (heap γ (s.install (s.liveInt z)) ∗
      owner γ s.blocks.size .auto .int 1 ∗ slice γ s.addr 0 [z]) := by
  refine fresh_array (b := s.liveInt z) (xs := [z]) (by simp [before])
    ⟨nz,s.present _,rfl,rfl,rfl⟩ ?_ (s.old _) runtime
  rintro (_|i) x hx
  · simp at hx
    subst x
    exact ⟨nz,s.present _,by change 0 < 1; decide,rfl,rfl,rfl,rfl,trivial,runtime⟩
  · simp at hx

end Theseus.Logic.Indexed.Automatic.Site
