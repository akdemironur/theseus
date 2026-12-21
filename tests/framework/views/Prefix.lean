import Theseus.Framework.Intervals
import Theseus.Logic.CheckedBatch
import Theseus.Logic.Transfer

/-! A three-cell allocation starts with one initialized element. Two
actual stores fill it while an independently allocated empty array keeps
its owner. This is a memory fixture, with no assumption of reachability
from a particular translation unit. -/
noncomputable section
namespace Theseus.Tests.Prefix
open Framework.Structural Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def a : ArraySite := ⟨1,4,.dynamic true,3⟩
def z : ArraySite := ⟨2,7,.dynamic true,0⟩

def buffer : Block :=
  { storage := a.storage, generation := a.generation, ty := some .int, size := a.extent,
    fill := .uninit, cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 7) }

def blank : Block :=
  { storage := z.storage, generation := z.generation, ty := some .int, size := z.extent,
    fill := .uninit, cells := ∅ }

def before : Memory := ⟨#[none,some buffer,some blank],[]⟩
def mid := put before (advance a.base ([7] : List Int).length) buffer (.num 11)
def two := {buffer with cells := buffer.cells.insert 1 (.num 11)}
def after := put mid (advance a.base ([7,11] : List Int).length) two (.num 13)

def start := a.initialized [7] 2
def next := a.initialized [7,11] 1
def done := a.interval [7,11,13]
def sibling := z.interval []

theorem first : Slot before ⟨1,0⟩ buffer 4 .int .live (.num 7) :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
theorem spare : Slot before ⟨1,1⟩ buffer 4 .int .live .uninit :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem tail : Slot before ⟨1,2⟩ buffer 4 .int .live .uninit :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem last : Slot mid ⟨1,2⟩ two 4 .int .live .uninit := by
  obtain ⟨b,atTail⟩ := spare.frame tail (by decide) (.num 11)
  have written := spare.after (w := .num 11) trivial
  have eq : b = two := Option.some.inj
    (Option.some.inj (atTail.present.symm.trans written.present))
  exact eq ▸ atTail

theorem stores :
    before.load (.loc ⟨1,0⟩) = .ok (.num 7) ∧
    before.load (.loc ⟨1,1⟩) = .error (.ub "read of indeterminate value") ∧
    before.write (.loc ⟨1,1⟩) (.num 11) = .ok mid ∧
    mid.load (.loc ⟨1,2⟩) = .error (.ub "read of indeterminate value") ∧
    mid.write (.loc ⟨1,2⟩) (.num 13) = .ok after ∧
    after.load (.loc ⟨1,0⟩) = .ok (.num 7) ∧
    after.load (.loc ⟨1,1⟩) = .ok (.num 11) ∧
    after.load (.loc ⟨1,2⟩) = .ok (.num 13) := by
  obtain ⟨_,old⟩ := spare.frame first (by decide) (.num 11)
  obtain ⟨_,left⟩ := last.frame old (by decide) (.num 13)
  obtain ⟨_,middle⟩ := last.frame (spare.after (w := .num 11) trivial) (by decide) (.num 13)
  have right := last.after (w := .num 13) trivial
  exact ⟨first.load (by intro h; cases h),spare.uninitialized,spare.write _,last.uninitialized,
    last.write _,left.load (by intro h; cases h),middle.load (by intro h; cases h),
    right.load (by intro h; cases h)⟩

theorem initialValid : (start.product sibling).Valid before :=
  ⟨⟨⟨by decide,rfl⟩,buffer,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
   ⟨⟨by decide,rfl⟩,blank,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
   by simp [Framework.Structural.Shape.Apart,Framework.Structural.Shape.support,
      start,sibling,ArraySite.interval,ArraySite.initialized,ArraySite.backing,a,z]⟩

theorem midValid : (next.product sibling).Valid mid := by
  have fresh : next.Valid mid :=
    ArraySite.extendValid (a := a) (xs := [7]) (free := 1) initialValid.1 spare 11
  have changes : Changes before mid 0 (· = 1) := Changes.write spare (.num 11) rfl
  refine Framework.Structural.Shape.replace initialValid fresh ?_ ?_
  · intro j mem
    apply changes.same _ (initialValid.2.1.bound mem)
    obtain rfl := List.mem_singleton.mp (show j ∈ [2] from mem)
    decide
  · show ∀ j ∈ [1], j ∉ [2]
    decide

theorem finalValid : (done.product sibling).Valid after := by
  have filled := ArraySite.extendValid (a := a) (xs := [7,11]) (free := 0) midValid.1 last 13
  rw [ArraySite.full] at filled
  have changes : Changes mid after 0 (· = 1) := Changes.write last (.num 13) rfl
  have kept : sibling.Valid after := by
    apply midValid.2.1.frame changes
    intro j mem
    obtain rfl := List.mem_singleton.mp (show j ∈ [2] from mem)
    decide
  exact ⟨filled,kept,by show ∀ j ∈ [1], j ∉ [2]; decide⟩

/-- A zero-length range retains the allocation and a legal one-past
pointer even though dereferencing index zero would be out of bounds. -/
theorem allocatedEmpty :
    (∃ b, Allocation after 2 b (.dynamic true) .int 0 ∧ b.generation = 7 ∧ b.phase = .live) ∧
    after.offset (.ptr z.base) 0 = .ok (.ptr z.base) ∧
    after.load (.loc z.base) = .error (.ub "out-of-bounds access") := by
  obtain ⟨_,range,alloc⟩ := ArraySite.physical (a := z) (m := after)
    (check := z.extent = ([] : List Int).length)
    (body := fun γ => slice γ z.base z.generation []) finalValid.2.1 rfl
  obtain ⟨b,owned,gen,phase⟩ := alloc
  exact ⟨⟨b,owned,gen,phase⟩,range.one_past,
    past_end (a := z.base) (n := 0) owned.nz owned.present owned.extent.symm⟩

def entries : Batch :=
  [(ownerKey 1,.owner (.dynamic true) .int 3),
   (cellKey ⟨1,0⟩,.cell 4 .int .live (.num 7)),
   (cellKey ⟨1,1⟩,.cell 4 .int .live .uninit),
   (cellKey ⟨1,2⟩,.cell 4 .int .live .uninit),
   (ownerKey 2,.owner (.dynamic true) .int 0)]

theorem validated : ∀ k e, (k,e) ∈ entries → Valid before k e := by
  intro k e mem
  simp only [entries,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := buffer) ⟨by decide,rfl,rfl,rfl,rfl⟩
  · exact .element first
  · exact .element spare
  · exact .element tail
  · exact .allocation (b := blank) ⟨by decide,rfl,rfl,rfl,rfl⟩

variable {γ : GName}

theorem issue : heap γ {} ⊢ |==> (heap γ before ∗ (start.product sibling).issued γ) := by
  have batch : heap γ {} ⊢ |==> (heap γ before ∗ tickets γ entries) :=
    Batch.issue (by decide) validated
      (fun k e h => (absent_empty k e h).elim) (fun k e h => (absent_empty k e h).elim)
  have pack : tickets γ entries ⊢ (start.product sibling).issued γ := by
    change owner γ 1 (.dynamic true) .int 3 ∗ integer γ ⟨1,0⟩ 4 7 ∗
      cell γ ⟨1,1⟩ 4 .int .live .uninit ∗ cell γ ⟨1,2⟩ 4 .int .live .uninit ∗
      owner γ 2 (.dynamic true) .int 0 ∗ emp ⊢
      (owner γ 1 (.dynamic true) .int 3 ∗ integer γ ⟨1,0⟩ 4 7 ∗
        cell γ ⟨1,1⟩ 4 .int .live .uninit ∗ cell γ ⟨1,2⟩ 4 .int .live .uninit ∗ emp) ∗
        owner γ 2 (.dynamic true) .int 0 ∗ emp
    iintro ⟨O,X,U,V,E,-⟩
    iframe
  iintro W
  imod batch $$ W with ⟨W,T⟩
  imodintro
  iframe W
  iapply pack $$ T

/-- Apply an indexed write to the selected side. Reassembly consumes the
replacement prefix while restoring the untouched allocation. -/
theorem extendFramed {m : Memory} {b : Block} {xs : List Int} {n : Nat}
    (atEnd : Slot m (advance a.base xs.length) b a.generation .int .live .uninit) (x : Int) :
    heap γ m ∗ ((a.initialized xs (n+1)).product sibling).issued γ ⊢ |==>
      (heap γ (put m (advance a.base xs.length) b (.num x)) ∗
       ((a.initialized (xs ++ [x]) n).product sibling).issued γ) := by
  iintro ⟨W,P⟩
  ihave ⟨X,F⟩ := Framework.Structural.Shape.expose (a.initialized (xs ++ [x]) n) $$ P
  imod ArraySite.extend (a := a) (xs := xs) (free := n) atEnd x $$ [$W $X] with ⟨W,Y⟩
  imodintro
  iframe W
  iapply F $$ Y

theorem fill : heap γ {} ⊢ |==> (heap γ after ∗ owner γ 1 (.dynamic true) .int 3 ∗
    slice γ ⟨1,0⟩ 4 [7,11] ∗ slice γ ⟨1,2⟩ 4 [13] ∗ owner γ 2 (.dynamic true) .int 0) := by
  have step : heap γ before ∗ (start.product sibling).issued γ ⊢ |==>
      (heap γ mid ∗ (next.product sibling).issued γ) :=
    extendFramed (xs := [7]) (n := 1) spare 11
  have finish : heap γ mid ∗ (next.product sibling).issued γ ⊢ |==>
      (heap γ after ∗ (done.product sibling).issued γ) := by
    have change := extendFramed (γ := γ) (xs := [7,11]) (n := 0) last 13
    rw [ArraySite.full] at change
    exact change
  have separate : done.issued γ ⊢ owner γ 1 (.dynamic true) .int 3 ∗
      slice γ ⟨1,0⟩ 4 [7,11] ∗ slice γ ⟨1,2⟩ 4 [13] :=
    (ArraySite.divide (a := a) (xs := [7,11]) (ys := [13])).1
  have empty : sibling.issued γ ⊢ owner γ 2 (.dynamic true) .int 0 :=
    (ArraySite.empty (a := z)).1
  iintro W
  imod issue $$ W with T
  imod step $$ T with T
  imod finish $$ T with ⟨W,T⟩
  imodintro
  ihave ⟨A,Z⟩ := Framework.Structural.Shape.split.1 $$ T
  ihave ⟨O,L,R⟩ := separate $$ A
  ihave E := empty $$ Z
  iframe

theorem covered : Covers before entries (· = 1) := by
  intro k e valid own
  cases valid with
  | allocation => exact (congrArg ownerKey own).symm ▸
      (show ownerKey 1 ∈ entries.map Prod.fst from .head _)
  | @element d b _ _ _ _ slot =>
    have here : before.blocks[d.block]? = some (some buffer) := by
      rw [show d.block = 1 from own]; rfl
    have same := Option.some.inj (Option.some.inj (slot.present.symm.trans here))
    subst b
    have bound : d.index < 3 := slot.bound
    change d.block = 1 at own
    have choices : d.index = 0 ∨ d.index = 1 ∨ d.index = 2 := by omega
    rcases choices with h|h|h <;> simp [entries,cellKey,own,h]

theorem missingOwner : ¬Covers before entries.tail (· = 1) := by
  intro cover
  have root : Valid before (ownerKey 1) (.owner (.dynamic true) .int 3) :=
    validated _ _ (.head _)
  have mem := cover _ _ root rfl
  simp [entries,cellKey,ownerKey] at mem

theorem duplicate :
    ¬ (start.product (a.interval [7,11,13])).Valid before :=
  ArraySite.noDouble (a := a) (.head _) (.head _)

theorem stale : ¬ (({a with generation := 3}).initialized [7] 2).Valid before := by
  rintro ⟨_,b,present,_,_,_,gen,_⟩
  have eq : buffer = b := Option.some.inj (Option.some.inj
    ((show before.blocks[1]? = some (some buffer) from rfl).symm.trans present))
  subst b
  cases gen

theorem staleTicket :
    heap γ before ∗ cell γ ⟨1,1⟩ 3 .int .live .uninit ⊢ False := by
  iintro H
  ihave %proof := Indexed.agreement $$ H
  obtain ⟨b,staleSlot⟩ := proof
  have eq := Option.some.inj (Option.some.inj (staleSlot.present.symm.trans spare.present))
  subst b
  cases staleSlot.gen

/-- An uninitialized scalar inside its lifetime may be written. A
reserved scalar at the same address has not started its lifetime. -/
def pending : Memory := {before with blocks :=
  #[none,some {buffer with scalarPrefix := some 1},some blank]}

theorem phase :
    ¬ start.Valid pending ∧
    pending.write (.loc ⟨1,1⟩) (.num 11) =
      .error (.ub "array element outside its lifetime") ∧
    ¬∃ b, Slot pending ⟨1,1⟩ b 4 .int .live .uninit := by
  refine ⟨?_,rfl,?_⟩
  · rintro ⟨_,b,present,_,_,_,_,_,_,prefixPhase⟩
    have eq : b = {buffer with scalarPrefix := some 1} :=
      Option.some.inj (Option.some.inj (present.symm.trans rfl))
    subst b
    cases prefixPhase
  rintro ⟨b,h⟩
  have eq : b = {buffer with scalarPrefix := some 1} :=
    Option.some.inj (Option.some.inj (h.present.symm.trans rfl))
  subst b
  cases h.state

theorem overflow :
    ¬ (a.initialized [7,11,13] 1).Valid after ∧
    after.write (.loc ⟨1,3⟩) (.num 17) = .error (.ub "out-of-bounds access") ∧
    ¬∃ b, Slot after ⟨1,3⟩ b 4 .int .live .uninit := by
  refine ⟨fun h => (show (3 : Nat) ≠ 4 from by decide) h.1.2,rfl,?_⟩
  rintro ⟨b,h⟩
  have eq : b = {two with cells := two.cells.insert 2 (.num 13)} :=
    Option.some.inj (Option.some.inj (h.present.symm.trans rfl))
  subst b
  exact Nat.lt_irrefl 3 h.bound

#print axioms fill
#print axioms finalValid

end Theseus.Tests.Prefix
