import Theseus.Library.Unique.Automatic
import Theseus.Library.Unique.Calls

/-! The constructor's destination is already reserved. Its member uses the
first fresh block after evaluating the actual arguments. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

namespace Fresh
variable (f : Fresh) (m : Memory)

def building := {(f.site m).header with phase := Phase.constructing}

def placeholder : Block :=
  {storage := .member, phase := .reserved, ty := some (.ptr .int), size := 1,
   fill := .uninit, cells := ∅, position := some (f.bs.size,0)}

def stage (member : Block) : Memory :=
  ⟨(m.blocks.setIfInBounds f.bs.size (some (f.building m))).push (some member),m.scopes⟩

def started := f.stage m f.placeholder
def initialized (q : Point) := f.stage m ((f.site m).image q)

def published (q : Point) (n : Nat) : Memory :=
  ⟨Object.holes ((m.blocks.setIfInBounds f.bs.size (some (f.site m).header)).push
    (some ((f.site m).image q))) n,f.scheduled :: f.rest⟩

end Fresh

namespace Pending
open Fresh

variable {f : Fresh} {m : Memory} {q : Point} {n j : Nat} {b : Block}

theorem outside (h : Pending f m) (target : Target m (some j)) : j ≠ f.bs.size := by
  intro eq
  subst j
  obtain ⟨_,a,_⟩ := target
  cases Option.some.inj (Option.some.inj (h.root.symm.trans a.present))
  cases a.storage

theorem started_size (f : Fresh) (m : Memory) :
    (f.started m).blocks.size = m.blocks.size+1 := by simp [started,stage]

theorem stage_root (h : Pending f m) (b : Block) :
    (f.stage m b).blocks[f.bs.size]? = some (some (f.building m)) := by
  simp [stage,Array.getElem?_push,h.bound,Nat.ne_of_lt h.bound]

theorem stage_old (f : Fresh) (m : Memory) (b : Block) (lt : j < m.blocks.size)
    (ne : j ≠ f.bs.size) : (f.stage m b).blocks[j]? = m.blocks[j]? := by
  simp [stage,Array.getElem?_push,ne.symm,Nat.ne_of_lt lt]

theorem stage_element (h : Pending f m) (b : Block) :
    (f.stage m b).element f.loc = .ok (f.building m) := by
  simp [Memory.element,Memory.storageAt,loc,h.nz,h.stage_root,building,Site.header]

theorem stage_target (h : Pending f m) (target : Target m q) (b : Block) :
    Target (f.stage m b) q := by
  refine target.transport ?_
  intro j eq lt
  subst q
  exact stage_old _ _ _ lt (h.outside target)

theorem created (h : Pending f m) (q : Point) (n : Nat) :
    Created f m (f.published m q n) (1+n) (fun _ => False) := by
  have rt : (f.published m q n).constantFloor = none := by
    have := h.runtime
    simpa [Memory.constantFloor,h.scopes,published,scheduled,Memory.schedule] using this
  refine ⟨rfl,rt,by simp [published,Object.holes_size,Nat.add_assoc],?_,?_,by simp⟩
  · intro j lt ne _
    unfold published
    rw [Object.holes_at (by simp; omega)]
    simp [Array.getElem?_push,ne.symm,Nat.ne_of_lt lt]
  · intro j lo hi
    let x : Memory := ⟨(m.blocks.setIfInBounds f.bs.size (some (f.site m).header)).push
      (some ((f.site m).image q)),m.scopes⟩
    exact (Changes.holes x n (fun _ => False)).retired j (by simp [x]; omega) hi

theorem published_ready (h : Pending f m) (target : Target m q) (n : Nat) :
    Ready (f.published m q n) (f.site m) q := by
  have post := h.created q n
  have a : (f.published m q n).blocks[(f.site m).root]? = some (some (f.site m).header) := by
    simp only [published,site]
    rw [Object.holes_at (by simp; have := h.bound; omega)]
    simp [Array.getElem?_push,h.bound,Nat.ne_of_lt h.bound]
  have field : (f.published m q n).blocks[m.blocks.size]? = some (some ((f.site m).image q)) := by
    simp only [published]
    rw [Object.holes_at (by simp)]
    simp only [Array.getElem?_push,Array.size_setIfInBounds,↓reduceIte]
  refine ⟨⟨h.nz,h.bound,a,⟨_,field⟩⟩,
    ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h.bound),field,Nat.zero_lt_one,rfl,rfl,rfl,rfl,
      ptr_shape _,post.runtime⟩,target.transport ?_⟩
  intro j eq lt
  subst q
  exact post.other j lt (h.outside target) id

theorem beginRecord {p : Program} (h : Pending f m) (room : m.blocks.size < 2^31) :
    m.beginRecord Source.record.fields (some ty) p.records none none false (some f.loc) =
      .ok (f.started m,.loc f.loc) := by
  have elem : m.element f.loc = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,loc,h.nz,h.root,reserved]
  have storage : m.storageAt f.loc = .ok f.reserved := by
    simp [Memory.storageAt,loc,h.nz,h.root]
  have held : m.retainedMember? (some f.loc) = none := by
    simp [Memory.retainedMember?,loc,h.root,reserved]
  rw [Memory.beginRecord,held]
  have layout : Memory.layout p.records (p.records.length+1) Source.record.fields =
      .ok ⟨8,8,[(0,8)]⟩ := rfl
  simp only [Memory.record,h.scopes,Bind.bind,Except.bind,Pure.pure,Except.pure,layout,
    elem,storage,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have dest : (f.loc.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some ty && (f.reserved.storage == Storage.member ||
      f.named.owned.contains f.loc.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  have add : m.reserveMember (.ptr .int) (f.bs.size,0) 8 false =
      .ok (⟨m.blocks.push (some f.placeholder),m.scopes⟩,(f.site m).field) := by
    have limit : ¬ m.blocks.size ≥ 2^31 := by omega
    simp [Memory.reserveMember,Memory.reserve,limit]
    rfl
  simp only [Source.record,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.loc.block = f.bs.size by rfl,
    Source.data,add,show Memory.isBaseSlot ⟨"d0",.ptr .int,false⟩ = false by rfl,
    Bool.false_eq_true,↓reduceIte]
  simp [started,stage,h.scopes,reserved,show (Storage.auto == Storage.auto) = true by rfl,Array.setIfInBounds,Array.set_push,h.bound,Nat.lt_succ_of_lt h.bound]
  rfl

end Pending
end Theseus.Library.Unique
