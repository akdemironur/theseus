import ArrayState
import Theseus.Framework.Expired

noncomputable section
namespace Transfer.Array
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {a : Item} {xs : Raw} {k : Code} {vs : Stack}

def ended (m : Memory) (a : Item) (xs : Raw) :=
  OneField.replace m (a.root+1) (OneField.ended (member a.root xs))

def release (m : Memory) (a : Item) (xs : Raw) : Memory :=
  let t := ended m a xs
  {t with blocks := (t.blocks.setIfInBounds a.root none).setIfInBounds (a.root+1) none}

/-- Retire the member lifetime before reclaiming both blocks at the owner. -/
theorem destroyArray (field : m.blocks[a.root+1]? = some (some (member a.root xs))) :
    To p (.live (.destroy "" (.loc (site a).field) :: k) vs m)
      (.live k vs (ended m a xs)) := by
  let d := (site a).field
  have stored : m.blocks[d.block]? = some (some (member a.root xs)) := field
  have nz : d.block ≠ 0 := Nat.succ_ne_zero _
  have valid : missingReplacement m (.loc d) = none := by
    simp [missingReplacement,stored,member]
  have ok : m.implicitDestruction (.loc d) = .ok m := by
    simp only [Memory.implicitDestruction,Memory.storageAt,nz,stored,↓reduceIte,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live (.destroyMembers (.loc d) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc d) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · change RollbackTrace.observe (.live (.destroy "" (.loc d) :: k) vs m) _ = _
    simp [RollbackTrace.observe,stored]
  refine To.step (u := .live (.endObject (.loc d) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc d) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,stored]
    rfl
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc d))] = _
  simp only [Memory.finishDestruction,stored]
  rfl

theorem teardown
    (header : m.blocks[a.root]? = some (some ((site a).header .destroying)))
    (field : m.blocks[a.root+1]? = some (some (member a.root xs))) :
    To p (.live (.destroyMembers (.loc (site a).loc) :: k) vs m)
      (.live k vs (release m a xs)) := by
  have lt := (_root_.Array.getElem?_eq_some_iff.mp field).choose
  let rest := Instr.endObject (.loc (site a).loc) :: k
  refine To.step (u := .live (.destroy "" (.loc (site a).field) :: rest) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc (site a).loc) m ++ k) vs m] = _
    have present : m.blocks[(site a).field.block]? = some (some (member a.root xs)) := field
    have head : m.blocks[(site a).root]? = some (some ((site a).header .destroying)) := header
    simp only [memberCode,Memory.memberActions,OneField.Site.loc,head,OneField.Site.header,
      Memory.fieldActions,List.reverse_cons,List.reverse_nil,List.nil_append,List.filterMap_cons,
      List.filterMap_nil,Bind.bind,Option.bind,Pure.pure,present]
    rfl
  refine (destroyArray field).trans ?_
  let after := ended m a xs
  have hdr : after.blocks[(site a).root]? = some (some ((site a).header .destroying)) := by
    simp [after,ended,OneField.replace,site,header]
  have last : (after.blocks.setIfInBounds a.root none)[a.root+1]? =
      some (some (OneField.ended (member a.root xs))) := by
    simp [after,ended,OneField.replace,lt]
  have len : after.blocks.size = m.blocks.size := by simp [after,ended,OneField.replace]
  obtain ⟨n,size⟩ : ∃ n, after.blocks.size = n+1+1 := ⟨after.blocks.size-2,by omega⟩
  refine Segment.one ?_ rfl
  change [State.live k vs (after.finishDestruction (.loc (site a).loc))] = _
  simp only [Memory.finishDestruction,OneField.Site.loc,hdr]
  change [State.live k vs ⟨Memory.retire after.blocks.size after.blocks (site a).root,after.scopes⟩] = _
  rw [size,Memory.retire,hdr]
  change [State.live k vs
    ⟨Memory.retire (n+1) (after.blocks.setIfInBounds a.root none) (a.root+1),after.scopes⟩] = _
  rw [Memory.retire,last]
  rfl

def returned (m : Memory) (a : Item) := Method.padded (OneField.ending m (site a)) 1

def retired (m : Memory) (a : Item) (xs : Raw) := release (returned m a) a xs

theorem leaving (link : Header.Linked library p) (h : Image m a xs)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Dispose p shape.dtor (.loc (site a).loc) m (retired m a xs)
      [.entered ⟨(site a).loc,0,shape.dtor⟩] := by
  intro k vs
  let d := destroy.link link
  refine (OneField.enter (s := site a) d.found rfl h.nz h.root h.runtime room).trans (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  have path : MethodBody d shape.name (site a).loc .none .none []
      (OneField.ending m (site a)) (OneField.ending m (site a)) .unit 1 :=
    MethodBody.fall rfl (of_decide_eq_true rfl)
  refine (path (OneField.tail (site a) k) vs).trans (Segment.trans (Segment.one rfl rfl) ?_)
  have bound := (_root_.Array.getElem?_eq_some_iff.mp h.arr).choose
  have root : a.root < m.blocks.size := by omega
  have hdr : (returned m a).blocks[a.root]? = some (some ((site a).header .destroying)) := by
    rw [returned,Method.padded,Object.holes_at (by simp [OneField.ending,OneField.replace,root])]
    simp [OneField.ending,OneField.replace,site,root]
  have arr : (returned m a).blocks[a.root+1]? = some (some (member a.root xs)) := by
    rw [returned,Method.padded,Object.holes_at (by simp [OneField.ending,OneField.replace,bound])]
    simp [OneField.ending,OneField.replace,site,h.arr]
  exact (teardown hdr arr).trans (Segment.one rfl rfl)

theorem expired (h : Image m a xs) :
    Expired m (retired m a xs) 1 (fun j => j ∈ shape.owned a) := by
  have bound := (_root_.Array.getElem?_eq_some_iff.mp h.arr).choose
  have root : a.root < m.blocks.size := by omega
  have size : (retired m a xs).blocks.size = m.blocks.size+1 := by
    simp [retired,release,ended,OneField.replace,returned,Method.padded,OneField.ending,Object.holes_size]
  refine ⟨rfl,size,?_,?_,?_⟩
  · intro j mem
    rcases owned.mp mem with rfl | rfl <;>
      simp [retired,release,ended,OneField.replace,returned,Method.padded,OneField.ending,
        Object.holes_size,Nat.lt_succ_of_lt root,root]
  · intro j lo hi
    have eq : j = m.blocks.size := by omega
    subst j
    simp [retired,release,ended,OneField.replace,returned,Method.padded,OneField.ending,site,
      Object.holes,Nat.ne_of_lt bound,Nat.ne_of_lt root]
    simp [_root_.Array.getElem_push]

  · intro j lt outside
    have nroot : a.root ≠ j := fun eq => outside (owned.mpr (.inl eq.symm))
    have nmember : a.root+1 ≠ j := fun eq => outside (owned.mpr (.inr eq.symm))
    simp [retired,release,ended,OneField.replace,returned,Method.padded,OneField.ending,site,
      Object.holes,nroot,nmember,_root_.Array.getElem?_push,Nat.ne_of_lt lt]

theorem cleanup (link : Header.Linked library p) : WithInt p book := by
  constructor
  intro m γ k vs a ready room
  have ok : Ready m a := ready
  obtain ⟨xs,h⟩ := ok.image
  have endOf := expired h
  apply Expired.revoke (leaving link h room) endOf h.runtime h.covers .rfl
  iintro -
  ipureintro
  refine ⟨rfl,endOf.scopes,endOf.size,?_,endOf.runtime h.runtime,endOf.other,endOf.expired,endOf.holes⟩
  have nz := h.nz
  exact (endOf.other 0 (_root_.Array.getElem?_eq_some_iff.mp ok.zero).choose
    (by simp [owned,Ne.symm nz])).trans ok.zero

end Transfer.Array
