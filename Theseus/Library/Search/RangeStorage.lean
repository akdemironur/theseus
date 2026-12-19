import Theseus.Library.Search.RangeLayout
import Theseus.Library.Search.Window
import Theseus.Library.LocalAggregate
import Theseus.Library.OneField

/-! Storage for the public argument Range<T>. Every aggregate field
starts reserved and gains its own scalar lifetime on initialization. -/
namespace Theseus.Library.Search
open Logic Logic.Indexed

theorem Template.numeric (d : Template) : d.elem = .int ∨ d.elem = .uint := by
  cases h : d.kind <;> simp [Template.elem,h,Scalar.ty]

structure Request where
  first : Nat
  last : Nat
  key : Int

inductive Field
  | first | last | key

namespace Field
def number : Field → Nat
  | .first => 1
  | .last => 2
  | .key => 3

def off : Field → Nat
  | .first => 0
  | .last => 4
  | .key => 8

def name (d : Template) : Field → String
  | .first => d.firstField
  | .last => d.lastField
  | .key => d.keyField

def ty (d : Template) : Field → Ty
  | .first | .last => .uint
  | .key => d.elem

def value (r : Request) : Field → Int
  | .first => r.first
  | .last => r.last
  | .key => r.key

theorem numeric (u : Field) (d : Template) : u.ty d = .int ∨ u.ty d = .uint := by
  cases u <;> first | exact .inr rfl | exact d.numeric

theorem scalar (u : Field) (d : Template) : Memory.scalarElement (u.ty d) = true := by
  rcases u.numeric d with h|h <;> rw [h] <;> rfl

end Field

structure RangeSite where
  bs : Array (Option Block)
  scope : Scope
  rest : List Scope
  id : String

namespace RangeSite
variable (f : RangeSite) (d : Template) (r : Request)

def site : LocalAggregate.Site := ⟨f.bs,f.scope,f.rest,f.id,d.rangeName⟩
def loc : Addr := ⟨f.bs.size,0⟩
def addr (u : Field) : Addr := ⟨f.bs.size + u.number,0⟩
def binding (u : Field) : Member := ⟨u.name d,false,some (f.addr u),u.off⟩

def header (phase : Phase) : Block :=
  {storage := .auto, size := 1, ty := some d.rangeTy, fill := .uninit, cells := ∅
   localDecl := some f.id, phase, recordBytes := 12
   fields := [f.binding d .first,f.binding d .last,f.binding d .key]}

def reserved (u : Field) : Block :=
  {storage := .member, size := 1, ty := some (u.ty d), fill := .uninit, cells := ∅
   phase := .reserved, position := some (f.bs.size,u.off)}

def live (u : Field) := OneField.member f.bs.size u.off (u.ty d) (.num (u.value r))
def cell (k : Nat) (u : Field) := if u.number ≤ k then f.live d r u else f.reserved d u

def blocks (root : Block) (k : Nat) :=
  (((f.bs.push (some root)).push (some (f.cell d r k .first))).push
    (some (f.cell d r k .last))).push (some (f.cell d r k .key))

def stage (k : Nat) : Memory :=
  ⟨f.blocks d r (f.header d .constructing) k,(f.site d).named :: f.rest⟩

def after : Memory :=
  ⟨f.blocks d r (f.header d .live) 3,(f.site d).scheduled :: f.rest⟩

theorem headerAt (k : Nat) (root : Block) :
    (f.blocks d r root k)[f.bs.size]? = some (some root) := by
  simp only [blocks,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem fieldAt (k : Nat) (root : Block) (u : Field) :
    (f.blocks d r root k)[(f.addr u).block]? = some (some (f.cell d r k u)) := by
  cases u <;> simp only [blocks,addr,Field.number,Array.getElem?_push,Array.size_push]
  all_goals repeat' first | rfl | omega | split

theorem ready (u : Field) :
    (f.after d r).blocks[(f.addr u).block]? = some (some (f.live d r u)) := by
  rw [after,fieldAt]
  cases u <;> rfl

theorem prior (j : Nat) (lt : j < f.bs.size) :
    (f.after d r).blocks[j]? = f.bs[j]? := by
  simp only [after,blocks,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem size : (f.after d r).blocks.size = f.bs.size + 4 := by simp [after,blocks]

variable {f d r} {p : Program} {j n : Nat} {m : Memory}

private theorem reserve (u : Field)
    (size : m.blocks.size = f.bs.size + u.number) (budget : f.bs.size + 4 ≤ 2^31) :
    m.reserveMember (u.ty d) (f.bs.size,u.off) 4 false =
      .ok (⟨m.blocks.push (some (f.reserved d u)),m.scopes⟩,f.addr u) := by
  have upper : u.number ≤ 3 := by cases u <;> decide
  unfold reserved
  rcases u.numeric d with h|h <;> rw [h] <;>
    simp [Memory.reserveMember,Memory.reserve,size,show ¬ f.bs.size + u.number ≥ 2^31 by omega] <;> rfl

set_option maxHeartbeats 600000 in
theorem prepare (layout : RangeLayout d) (nz : f.bs.size ≠ 0) (space : f.bs.size + 4 ≤ 2^31) :
    (f.site d).destination.beginRecord (Source.rangeRecord d).fields (some d.rangeTy)
      p.records none none false (some (f.site d).loc) =
        .ok (f.stage d r 0,.loc (f.site d).loc) := by
  let s := f.site d
  have nz' : s.bs.size ≠ 0 := nz
  change s.destination.beginRecord _ (some (.record s.cls)) _ _ _ _ (some s.loc) = _
  rw [Memory.beginRecord,s.held]
  simp only [Memory.record,show s.destination.scopes = s.named :: s.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout.range,s.element nz',s.storage nz',
    Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  rw [ite_eq_left s.owned]
  let add := fun (m : Memory) (u : Field) => Memory.mk (m.blocks.push (some (f.reserved d u))) m.scopes
  let a := add s.destination .first
  let b := add a .last
  have first : s.destination.reserveMember .uint (f.bs.size,0) 4 false =
      .ok (a,f.addr .first) :=
    reserve (d := d) .first (by simp [s,site,LocalAggregate.Site.destination,Field.number]) space
  have last : a.reserveMember .uint (f.bs.size,4) 4 false = .ok (b,f.addr .last) :=
    reserve (d := d) .last (by simp [a,add,s,site,LocalAggregate.Site.destination,Field.number]) space
  have key : b.reserveMember d.elem (f.bs.size,8) 4 false = .ok (add b .key,f.addr .key) :=
    reserve (d := d) .key (by simp [b,a,add,s,site,LocalAggregate.Site.destination,Field.number]) space
  simp only [Source.rangeRecord,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show s.loc.block = f.bs.size by rfl,
    first,last,key,layout.first,layout.last,layout.key,Bool.false_eq_true,↓reduceIte]
  simp (disch := omega) [stage,blocks,b,a,add,s,site,LocalAggregate.Site.destination,
    LocalAggregate.Site.reserved,show (Storage.auto == Storage.auto) = true by rfl,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end RangeSite
end Theseus.Library.Search
