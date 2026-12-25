import Theseus.ArrayLaws
import Theseus.ClassStorage
import Theseus.Library.IntList.Automatic
import Theseus.Library.IntList.Access
import Theseus.Library.RecordLocal
import Theseus.Library.Initializer

/-! Constructor layout. The null head starts its lifetime before the
constructor returns. Registration changes the root to live. -/
namespace Theseus.Library.IntList.Fresh
open Logic Logic.Indexed

variable (f : Fresh)

def reserved : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some f.id}

def placeholder : Block :=
  {storage := .member, size := 1, ty := some ptrTy, fill := .uninit, cells := ∅
   phase := .reserved, position := some (f.bs.size,0)}

def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩
def stage (b : Block) : Memory :=
  ⟨(f.bs.push (some (f.site.header .constructing))).push (some b),f.named :: f.rest⟩

def started := f.stage f.placeholder
def initialized := f.stage (f.site.member (.ptr .null))
def after : Memory :=
  ⟨((f.bs.push (some (f.site.header .live))).push (some (f.site.member (.ptr .null)))).push none,
    f.scheduled :: f.rest⟩

variable {f : Fresh} {p : Program} {i : Info} {vs : Stack} {k : Code}

theorem effects (runtime : f.before.constantFloor = none) (g : Guarded f.before) :
    Created f f.after ∧ Guarded f.after ∧ Ready f.after f.site [] := by
  have rt : f.after.constantFloor = none := by
    simpa [before,after,Memory.constantFloor,scheduled,Memory.schedule,named] using runtime
  have old : ∀ j, j < f.bs.size → f.after.blocks[j]? = f.bs[j]? := by
    intro j lt
    simp only [after,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have nz : f.bs.size ≠ 0 := g.nz
  refine ⟨⟨rfl,rt,by simp [after],?_,old⟩,(old 0 (Nat.pos_of_ne_zero nz)).trans g,
    ⟨nz,?_,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
      .nil,List.Pairwise.nil,fun _ _ => inside_nil⟩⟩
  all_goals
    simp only [after,site,Site.field,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split

theorem reserve (room : f.bs.size + 3 ≤ 2^31) :
    f.before.reserveLocal (RecordLocal.binding f.id cls) = .ok (f.destination,f.site.loc) := by
  have limit : ¬2147483648 ≤ f.bs.size := by omega
  simp [Memory.reserveLocal,Memory.reserve,before,limit]
  rfl

theorem beginRecord (g : Guarded f.before) (room : f.bs.size + 3 ≤ 2^31) :
    f.destination.beginRecord Source.record.fields (some ty) p.records none none false
      (some f.site.loc) = .ok (f.started,.loc f.site.loc) := by
  have nz : f.bs.size ≠ 0 := g.nz
  have elem : f.destination.element f.site.loc = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,site,Site.loc,nz,reserved,destination]
  have storage : f.destination.storageAt f.site.loc = .ok f.reserved := by
    simp [Memory.storageAt,site,Site.loc,nz,destination]
  have held : f.destination.retainedMember? (some f.site.loc) = none := by
    simp [Memory.retainedMember?,site,Site.loc,destination,reserved]
  have layout : Memory.layout p.records (p.records.length+1) Source.record.fields =
      .ok ⟨8,8,[(0,8)]⟩ := rfl
  apply Memory.beginRecord_iff.mp
  refine .ordinary (by simp [Memory.retainedMember_iff,held]) ?_
  simp only [Memory.record,show f.destination.scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storage,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have dest : (f.site.loc.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some ty && (f.reserved.storage == Storage.member ||
      f.named.owned.contains f.site.loc.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  have add : f.destination.reserveMember ptrTy (f.bs.size,0) 8 false =
      .ok (⟨f.destination.blocks.push (some f.placeholder),f.named :: f.rest⟩,f.site.field) := by
    have limit : ¬ f.destination.blocks.size ≥ 2^31 := by simp [destination]; omega
    simp [Memory.reserveMember,ptrTy,Memory.reserve,limit]
    rw [show f.destination.blocks.size = f.bs.size+1 by simp [destination]]
    rfl
  simp only [Source.record,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.site.loc.block = f.bs.size by rfl,
    Source.ptr,add,show Memory.isBaseSlot ⟨"d4",ptrTy,false⟩ = false by rfl,
    Bool.false_eq_true,↓reduceIte]
  simp (disch := omega) [started,stage,destination,reserved,show (Storage.auto == Storage.auto) = true by rfl,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

theorem root (g : Guarded f.before) :
    f.started.element f.site.loc = .ok (f.site.header .constructing) := by
  have nz : f.bs.size ≠ 0 := g.nz
  simp [Memory.element,Memory.storageAt,site,Site.loc,nz,started,stage,Site.header,
    Array.getElem?_push]

theorem publish (f : Fresh) :
    (Method.padded f.initialized 1).onExit dtorName (.loc f.site.loc) = f.after := by
  have pres : (Method.padded f.initialized 1).blocks[f.site.loc.block]? =
      some (some (f.site.header .constructing)) := by
    simp (disch := omega) [Method.padded,Object.holes,initialized,stage,site,Site.loc,Array.getElem?_push,Nat.add_assoc]
  simp only [Memory.onExit,Memory.markLive,pres,
    show (Method.padded f.initialized 1).scopes = f.named :: f.rest from rfl]
  change Memory.mk ((Method.padded f.initialized 1).blocks.setIfInBounds f.bs.size
    (some (f.site.header .live))) (f.scheduled :: f.rest) = _
  simp (disch := omega) [after,Method.padded,Object.holes,initialized,stage,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

end Theseus.Library.IntList.Fresh
