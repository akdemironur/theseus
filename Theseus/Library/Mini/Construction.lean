import Theseus.Library.Mini.Automatic
import Theseus.Library.Mini.Ownership
import Theseus.Library.Mini.Syntax

/-! Each constructor starts with four reserved member blocks. The k-th
stage has initialized the first k members. The concrete values are
parameters, for shared use by empty, move and growth construction. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

namespace Source

def ctor : Func := ⟨ctorName,[receiver ty,⟨"d22",planTy,true⟩],.void,.seq [
  .fieldInit plan (addr "78:54" planTy (variableAt "78:55" "d22" planTy)),
  .fieldInit data (null "78:64" tableTy),.fieldInit count (.lit (info "78:76") 0),
  .fieldInit capacity (.lit (info "78:84") 0),.block []],true⟩

theorem ctor_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == ctorName) = some ctor :=
  link.function rfl

end Source

inductive Column where
  | plan | data | count | capacity

namespace Column

def number : Column → Nat
  | .plan => 1
  | .data => 2
  | .count => 3
  | .capacity => 4

def offset : Column → Nat
  | .plan => 0
  | .data => 8
  | .count => 16
  | .capacity => 20

def field : Column → Param
  | .plan => Source.plan
  | .data => Source.data
  | .count => Source.count
  | .capacity => Source.capacity

def addr (c : Column) (s : Site) : Addr := ⟨s.root + c.number,0⟩

def value (q : State) : Column → Value
  | .plan => .ptr q.plan.loc
  | .data => .ptr q.ptr
  | .count => .num q.size
  | .capacity => .num q.cap

def pending (c : Column) (s : Site) : Block :=
  {storage := .member, phase := .reserved, ty := some c.field.ty, size := 1
   fill := .uninit, cells := ∅, position := some (s.root,c.offset)}

def image (c : Column) (s : Site) (q : State) :=
  OneField.member s.root c.offset c.field.ty (value q c)

def stage (c : Column) (s : Site) (q : State) (k : Nat) : Block :=
  if c.number ≤ k then c.image s q else c.pending s

theorem nz (c : Column) (s : Site) : (c.addr s).block ≠ 0 := by
  cases c <;> simp [addr,number]

theorem typed (c : Column) (q : State) : Shape c.field.ty (value q c) := by
  cases c <;> trivial

end Column

namespace Fresh

variable (f : Fresh) (q : State)

def objects (phase : Phase) (k : Nat) : Object.StorageMap :=
  ((((f.bs.push (some (f.site.header phase))).push (some (Column.plan.stage f.site q k))).push
    (some (Column.data.stage f.site q k))).push (some (Column.count.stage f.site q k))).push
    (some (Column.capacity.stage f.site q k))

def stage (k : Nat) : Memory := ⟨f.objects q .constructing k,f.named :: f.rest⟩
def started : Memory :=
  let bs := f.bs.push (some (f.site.header .constructing))
  ⟨(((bs.push (some (Column.plan.pending f.site))).push (some (Column.data.pending f.site))).push
     (some (Column.count.pending f.site))).push (some (Column.capacity.pending f.site)),
    f.named :: f.rest⟩
def after : Memory := ⟨(f.objects q .live 4).push none,f.scheduled :: f.rest⟩

theorem stage_zero : f.stage q 0 = f.started := rfl

theorem size (k : Nat) : (f.stage q k).blocks.size = f.bs.size + 5 := by
  simp [stage,objects]

theorem prior (k : Nat) (j : Nat) (lt : j < f.bs.size) : (f.stage q k).blocks[j]? = f.bs[j]? := by
  simp only [stage,objects,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem created (runtime : f.before.constantFloor = none) : Created f (f.after q) := by
  refine ⟨rfl,runtime,by simp [after,objects],?_,?_⟩
  · simp only [after,objects,Array.getElem?_push,Array.size_push]
    rfl
  · intro j lt
    simp only [after,objects,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split

theorem root (k : Nat) (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    Method.Direct (f.stage q k) f.site.loc (f.site.header .constructing) cls := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,rt⟩
  simp only [stage,objects,site,Site.loc,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem prior_plan {r : Plan} (h : PlanLayout f.before r) (k : Nat) :
    PlanLayout (f.stage q k) r :=
  h.transport (fun j _ lt => f.prior q k j lt) h.direct.runtime

theorem reserve (budget : f.bs.size + 6 ≤ 2^31) :
    f.before.reserveLocal f.binding = .ok (f.destination,f.site.loc) := by
  have limit : ¬ f.before.blocks.size ≥ 2^31 := by change ¬ f.bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,binding,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

end Fresh
end Theseus.Library.Mini
