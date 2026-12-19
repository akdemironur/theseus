import Theseus.Library.Mini.LocalObjects

/-! Layout and initialization of the three integer fields. -/
namespace Theseus.Library.Mini.LocalPlan
open Logic Logic.Indexed
inductive Counter where
  | allocations | copies | destroyed

namespace Counter
def number : Counter → Nat
  | .allocations => 1
  | .copies => 2
  | .destroyed => 3

def field : Counter → Param
  | .allocations => Source.allocations
  | .copies => Source.copies
  | .destroyed => Source.destroyed

def offset (c : Counter) := 4*(c.number-1)
def value : Counter → Value
  | .destroyed => .num 0
  | _ => .num (-1)
def addr (c : Counter) (f : Fresh) : Addr := ⟨f.bs.size+c.number,0⟩
def pending (c : Counter) (f : Fresh) : Block :=
  {storage := .member, phase := .reserved, ty := some .int, size := 1
   fill := .uninit, cells := ∅, position := some (f.bs.size,c.offset)}
def stage (c : Counter) (f : Fresh) (k : Nat) :=
  if c.number ≤ k then OneField.member f.bs.size c.offset .int c.value else c.pending f
theorem nz (c : Counter) (f : Fresh) : (c.addr f).block ≠ 0 := by
  cases c <;> simp [addr,number]
end Counter

def blocks (f : Fresh) (phase : Phase) (k : Nat) :=
  (((f.bs.push (some (f.plan.header phase))).push (some (Counter.allocations.stage f k))).push
    (some (Counter.copies.stage f k))).push (some (Counter.destroyed.stage f k))
def stage (f : Fresh) (k : Nat) : Memory := ⟨blocks f .constructing k,f.named :: f.rest⟩
abbrev frame (f : Fresh) (k : Nat) := Method.frame planCls f.site.loc .none (stage f k)
def after (f : Fresh) : Memory := ⟨(blocks f .live 3).push none,f.planScope :: f.rest⟩

variable {f : Fresh} {p : Program}

theorem root (k : Nat) (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    Method.Direct (stage f k) f.site.loc (f.plan.header .constructing) planCls := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,rt⟩
  simp only [stage,blocks,Fresh.site,Site.loc,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem owner (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (k : Nat) :
    fieldOwner (frame f k) none = .ok (.loc f.site.loc) := by
  let m := frame f k
  let d : Addr := ⟨(stage f k).blocks.size,0⟩
  have lookup : m.lookup "this" = .ok (.loc d) := rfl
  have present : m.blocks[d.block]? = some (some (Method.self planCls f.site.loc)) := by
    simp [m,Method.frame,Method.Arg.attach,d]
  have load : m.load (.loc d) = .ok (.ptr f.site.loc) := by
    have pos : d.block ≠ 0 := by simp [d,stage,blocks]
    simp only [Memory.load,Memory.element,Memory.storageAt,pos,present,↓reduceIte]
    rfl
  have obj : m.element f.site.loc = .ok (f.plan.header .constructing) :=
    ((root k nz rt).inside (arg := .none)).element
  change fieldOwner m none = _
  simp only [fieldOwner,lookup,load,Memory.deref,obj,Bind.bind,Except.bind]
  rfl

private theorem pending (u : Counter) :
    (frame f (u.number-1)).element (u.addr f) = .ok (u.pending f) := by
  have pres : (frame f (u.number-1)).blocks[(u.addr f).block]? =
      some (some (u.pending f)) := by
    cases u <;> simp only [frame,Method.frame,Method.Arg.attach,stage,blocks,Counter.addr,
      Counter.number,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,pres,u.nz,↓reduceIte]
  rfl

private theorem install (u : Counter) :
    (frame f (u.number-1)).initScalar (u.addr f) u.value = .ok (frame f u.number) := by
  simp only [Memory.initScalar,pending,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ok : (u.addr f).index = 0 ∧ (u.pending f).size = 1 ∧
      (u.pending f).phase = .reserved ∧ (u.pending f).scalarPrefix = none :=
    ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_left ok]
  cases u <;> simp (disch := omega) [frame,Method.frame,Method.Arg.attach,stage,blocks,
    Counter.addr,Counter.number,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl

theorem write (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (u : Counter) :
    (frame f (u.number-1)).initField (.loc f.site.loc) u.field u.value =
      .ok (frame f u.number) := by
  have elem : (frame f (u.number-1)).element f.site.loc =
      .ok (f.plan.header .constructing) :=
    ((root _ nz rt).inside (arg := .none)).element
  have select : (frame f (u.number-1)).member (.loc f.site.loc) u.field.id =
      .ok (.loc (u.addr f)) := by
    simp only [Memory.member,Memory.recordAt,elem,Bind.bind,Except.bind]
    cases u <;> rfl
  have commit := install (f := f) u
  cases u <;> simp only [Memory.initField,select,commit,Bind.bind,Except.bind] <;> rfl

theorem literal_int {j : Info} {n : Int} (int : j.ty = .int) (fits : Fits n) :
    literal j n = .num n := by
  unfold literal
  rw [int]
  change convert .int n = _
  have z := arithmetic_int fits
  simp [arithmetic] at z
  split at z <;> simp_all

theorem negative_one {m : Memory} {s t : String} :
    Eval p (.unary (Source.info s) "-" false (.lit (Source.info t) 1)) m (.num (-1)) m := by
  intro k vs
  refine To.step (u := .live (.eval (.lit (Source.info t) 1) ::
    .unary (Source.info s) "-" false :: k) vs m) rfl rfl ?_
  refine (Eval.lit _ _).trans (Segment.one ?_ rfl)
  change [applyUnary (Source.info s) "-" false k (literal (Source.info t) 1 :: vs) m] = _
  rw [show literal (Source.info t) 1 = .num 1 from literal_int rfl (by unfold Fits; decide)]
  simp [applyUnary,unaryOp,pop,checked,Source.info,arithmetic_int (n := -1) (by unfold Fits; decide),
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem body (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    Exec p Source.planCtor.body (frame f 0) (frame f 3) := by
  have a : Exec p (.fieldInit Source.allocations
      (.unary (Source.info "10:39") "-" false (.lit (Source.info "10:40") 1)))
      (frame f 0) (frame f 1) :=
    Initializer.scalar negative_one rfl (fun _ _ => rfl)
      (owner nz rt 0) (write nz rt .allocations)
  have c : Exec p (.fieldInit Source.copies
      (.unary (Source.info "10:51") "-" false (.lit (Source.info "10:52") 1)))
      (frame f 1) (frame f 2) :=
    Initializer.scalar negative_one rfl (fun _ _ => rfl)
      (owner nz rt 1) (write nz rt .copies)
  have d : Exec p (.fieldInit Source.destroyed (.lit (Source.info "10:66") 0))
      (frame f 2) (frame f 3) :=
    Initializer.scalar Eval.lit rfl (fun _ _ => rfl)
      (owner nz rt 2) (write nz rt .destroyed)
  intro k vs
  exact Arguments.seq.trans ((a _ _).trans ((c _ _).trans ((d _ _).trans
    (Arguments.block.trans (To.leave rfl)))))
end Theseus.Library.Mini.LocalPlan
