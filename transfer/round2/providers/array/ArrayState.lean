import ArrayModel
import Library
import Theseus.Framework.FieldEffect
import Theseus.Framework.FinalCall
import Theseus.Logic.Transfer
import Theseus.Logic.Subscript

noncomputable section
namespace Transfer.Array
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def layoutOf := cpp_select% (layout library shape.name)
def initialise := cpp_select% (definition library shape.ctor)
def update := cpp_select% (definition library submit.name)
def inspect := cpp_select% (definition library current.name)
def destroy := cpp_select% (definition library shape.dtor)

def key := match layoutOf.record.fields with
  | [f] => f.id
  | _ => ""

def input := match update.fn.params with
  | [_, x] => x.id
  | _ => ""

abbrev Item := Class.Object Model
abbrev Raw := Std.TreeMap Nat Value

def site (a : Item) : OneField.Site := ⟨shape.name,a.id,key,a.root,a.root+1⟩

def member (root : Nat) (xs : Raw) : Block :=
  {storage := .member, size := 2, ty := some .int, cells := xs, fill := .num 0,
   position := some (root,0)}

/-- The most recent command in each band. A clear command stays in
the low lane, so the high lane can be exposed without rewriting it. -/
def domain (s : Model) : Prop :=
  (-2147483648 ≤ s.1 ∧ s.1 ≤ 9) ∧ (s.2 = 0 ∨ 9 < s.2 ∧ s.2 ≤ 2147483647)

theorem initialDomain : domain (0,0) :=
  ⟨⟨by decide,by decide⟩,.inl rfl⟩

theorem baseDomain {s : Model} {x : Int} (ok : domain s) (fit : Fits x) (high : 9 < x) :
    domain (s.1,x) := ⟨ok.1,.inr ⟨high,fit.2⟩⟩

theorem lowDomain {s : Model} {x : Int} (ok : domain s) (fit : Fits x) (low : ¬ 9 < x) :
    domain (x,s.2) := ⟨⟨fit.1,Int.not_lt.mp low⟩,ok.2⟩

/-- Pin both array cells and their common member block, abstracting
over the internal tree shape. -/
structure Image (m : Memory) (a : Item) (xs : Raw) : Prop where
  nz : a.root ≠ 0
  root : m.blocks[a.root]? = some (some ((site a).header .live))
  arr : m.blocks[a.root+1]? = some (some (member a.root xs))
  first : xs.getD 0 (.num 0) = .num a.model.1
  second : xs.getD 1 (.num 0) = .num a.model.2
  runtime : m.constantFloor = none

structure Ready (m : Memory) (a : Item) : Prop where
  zero : m.blocks[0]? = some none
  ok : domain a.model
  image : ∃ xs, Image m a xs

/-- The owner of each allocation and both readable cells must be returned together. -/
def items (a : Item) : Batch :=
  [(ownerKey a.root,.owner .auto (.record shape.name) 1),
   (ownerKey (a.root+1),.owner .member .int 2),
   (cellKey ⟨a.root+1,0⟩,.cell 0 .int .live (.num a.model.1)),
   (cellKey ⟨a.root+1,1⟩,.cell 0 .int .live (.num a.model.2))]

variable {m out : Memory} {a : Item} {xs : Raw} {j : Nat}

theorem owned : j ∈ shape.owned a ↔ j = a.root ∨ j = a.root+1 := by
  simp [Class.Shape.owned, shape]

theorem Image.direct (h : Image m a xs) :
    Method.Direct m (site a).loc ((site a).header .live) shape.name :=
  ⟨h.nz,h.root,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.runtime⟩

theorem Image.head (h : Image m a xs) :
    Slot m (site a).field (member a.root xs) 0 .int .live (.num a.model.1) :=
  ⟨Nat.succ_ne_zero _,h.arr,by change 0 < 2; decide,rfl,rfl,rfl,h.first,trivial,h.runtime⟩

theorem Image.tail (h : Image m a xs) :
    Slot m ⟨a.root+1,1⟩ (member a.root xs) 0 .int .live (.num a.model.2) :=
  ⟨Nat.succ_ne_zero _,h.arr,Nat.lt_succ_self _,rfl,rfl,rfl,h.second,trivial,h.runtime⟩

theorem Image.transport (h : Image m a xs)
    (same : ∀ j ∈ shape.owned a, out.blocks[j]? = m.blocks[j]?)
    (runtime : out.constantFloor = none) : Image out a xs :=
  {h with root := (same _ (owned.mpr (.inl rfl))).trans h.root,
          arr := (same _ (owned.mpr (.inr rfl))).trans h.arr, runtime}

def view : Class.Realization shape where
  resource γ a := tickets γ (items a)
  valid := Ready
  active := by
    rintro m a ⟨_,_,_,h⟩
    exact ⟨_,h.root,rfl⟩
  present := by
    rintro m a j ⟨_,_,_,h⟩ mem
    rcases owned.mp mem with rfl | rfl
    · exact ⟨_,h.root⟩
    · exact ⟨_,h.arr⟩
  keep := by
    rintro m out a ⟨_,ok,xs,h⟩ same z rt
    exact ⟨z,ok,xs,h.transport same rt⟩

abbrev book := Class.table view

theorem unique (a : Item) : ((items a).map Prod.fst).Nodup := by
  simp [items,ownerKey,cellKey]

theorem source {k : Key} (h : k ∈ (items a).map Prod.fst) : k.1 ∈ shape.owned a := by
  simp only [items,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [owned, ownerKey,cellKey]

theorem Image.valid (h : Image m a xs) :
    ∀ k e, (k,e) ∈ items a → Valid m k e := by
  intro k e mem
  simp only [items,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .allocation (b := (site a).header .live) ⟨h.nz,h.root,rfl,rfl,rfl⟩
  · exact .allocation (b := member a.root xs) ⟨Nat.succ_ne_zero _,h.arr,rfl,rfl,rfl⟩
  · exact .element h.head
  · exact .element h.tail

theorem Image.covers (h : Image m a xs) :
    Covers m (items a) (fun j => j ∈ shape.owned a) := by
  intro k e hk mem
  rcases owned.mp mem with same | same
  · rw [hk.record same h.root rfl]
    exact .head _
  cases hk with
  | @allocation j _ _ _ _ _ =>
    change j = a.root+1 at same
    rw [congrArg ownerKey same]
    exact .tail _ (.head _)
  | @element d b _ _ _ _ slot =>
    change d.block = a.root+1 at same
    have present := slot.present
    rw [same,h.arr] at present
    cases Option.some.inj (Option.some.inj present)
    have bound : d.index < 2 := slot.bound
    have indices : d.index = 0 ∨ d.index = 1 := by omega
    rcases indices with e|e <;> simp [items,cellKey,same,e]

end Transfer.Array
