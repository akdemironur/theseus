import Theseus.Library.Search.ClientSyntax
import Theseus.Library.Search.RangeOwnership
import Theseus.Library.LocalRetire

/-! Storage of the array and range descriptor, independent of the calls
between initialization and scope exit. The client must collect the range
tickets before it can retire the array. -/
noncomputable section
namespace Theseus.Library.Search.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {a : Input} {f : File}

def receipts (γ : GName) (f : File) (a : Input) :=
  iprop(owner γ (buffer f).blocks.size .auto a.d.elem a.full.length ∗
    tickets γ ((descriptor f a).owned a.d a.request))

theorem Conditions.inputs (ok : Conditions f a) : Inputs ok.window (ready f a) := by
  let s := descriptor f a
  have lt : (buffer f).blocks.size < s.bs.size := by
    change (buffer f).blocks.size < ((buffer f).blocks.push _).size; simp
  have arr : (ready f a).blocks[(buffer f).blocks.size]? =
      some (some (Site.result a.full a.d.elem)) :=
    (s.prior a.d a.request _ lt).trans ((buffer f).present _)
  have nz : s.bs.size ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt lt)
  have data : Logic.Iter.Live (ready f a) ok.window.owner :=
    ⟨Nat.one_ne_zero,ok.extent.1,⟨_,arr,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  have record : Method.Direct (ready f a) s.loc (s.header a.d .live) a.d.rangeName :=
    ⟨nz,s.headerAt _ _ _ _,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩
  have mem : ∀ u : Field, MemberAt (ready f a) (s.header a.d .live) (u.name a.d) (u.ty a.d)
      (u.value a.request) := fun u =>
    ⟨_,_,_,_,RangeSite.found a.c.rangeLayout s u _,rfl,s.atField a.d a.request u rfl⟩
  exact ⟨data,⟨_,arr,rfl⟩,_,record,rfl,mem .first,mem .last,mem .key⟩

theorem Conditions.array (ok : Conditions f a) :
    heap γ {} ⊢ |==> (heap γ (initialized f a) ∗ owner γ (buffer f).blocks.size .auto
      a.d.elem a.full.length ∗ values γ ok.window 0 a.full) := by
  let s := buffer f
  have nz : s.blocks.size ≠ 0 := Nat.one_ne_zero
  have enter : heap γ {} ⊢ heap γ s.before := heap.transport (fun _ _ h => h) rfl
  have alloc : Allocation (initialized f a) s.blocks.size (Site.result a.full a.d.elem)
      .auto a.d.elem (a.full.map Value.num).length := by
    rw [List.length_map]
    exact Site.typed_allocation nz _
  have slots : ∀ j x, (a.full.map Value.num)[j]? = some x →
      Slot (initialized f a) ⟨s.blocks.size,j⟩ (Site.result a.full a.d.elem)
        0 a.d.elem .live x := by
    intro j x h
    rw [List.getElem?_map] at h
    obtain ⟨z,atIndex,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Site.typed_slot a.d.numeric nz rfl atIndex
  have issue := fresh_region (m := s.before) (γ := γ) (by rfl) alloc slots (s.old _) rfl
  rw [List.length_map] at issue
  exact enter.trans issue

variable (f : File) (a : Input) (n : Nat)

def returned := (descriptor f a).entry a.d a.request n
def exit : Code := [.jump .ret,.endCall "main" .int]
def afterRange := (descriptor f a).released a.d n
def outside : Memory := ⟨(afterRange f a n).blocks,[{}]⟩

theorem bindings :
    (returned f a n).scopes =
      [{names := [(f.rangeId,(descriptor f a).loc),(f.dataId,(buffer f).addr)],
        owned := [(descriptor f a).bs.size,(buffer f).blocks.size],
        exits := [("",.loc (descriptor f a).loc)]},{}] := by
  simp [returned,RangeSite.entry,Method.padded,RangeSite.after,RangeSite.site,
    LocalAggregate.Site.scheduled,Memory.schedule,LocalAggregate.Site.named,
    LocalAggregate.Site.loc,RangeSite.loc,descriptor]

theorem actions :
    (returned f a n).actions = [("",.loc (descriptor f a).loc)] := by
  have same : ∀ d : Addr, (Value.loc d == Value.loc d) = true := by
    intro d
    change (d.block == d.block && d.index == d.index) = true
    simp
  have root : (returned f a n).blocks[(descriptor f a).bs.size]? =
      some (some ((descriptor f a).header a.d .live)) := RangeSite.current _ _ _ _
  have arr : (returned f a n).blocks[(buffer f).blocks.size]? =
      some (some (Site.result a.full a.d.elem)) := by
    let s := descriptor f a
    have lt : (buffer f).blocks.size < s.bs.size := by
      change (buffer f).blocks.size < ((buffer f).blocks.push _).size; simp
    have bigger : (buffer f).blocks.size < (s.after a.d a.request).blocks.size := by rw [RangeSite.size]; omega
    exact (Object.holes_at bigger n).trans ((s.prior a.d a.request _ lt).trans ((buffer f).present _))
  simp [Memory.actions,bindings,RangeSite.loc,root,arr,RangeSite.header,Site.result,Site.active,
    show (Phase.live != Phase.ended) = true by rfl,Memory.interleaveExits,same]

theorem storage :
    (afterRange f a n).blocks[(buffer f).blocks.size]? = some (some (Site.result a.full a.d.elem)) :=
  LocalRetire.current

private theorem dead :
    (outside f a n).blocks[(descriptor f a).bs.size]? = some none := by
  have h := Changes.holes (initialized f a) (4+n) (fun _ => False)
  refine h.retired _ (Nat.le_refl _) ?_
  rw [Object.holes_size]
  change (initialized f a).blocks.size < (initialized f a).blocks.size + _
  omega

theorem clean : (afterRange f a n).leave =
    Dynamic.released (outside f a n) (buffer f).blocks.size := by
  let q := outside f a n
  let t := (descriptor f a).bs.size
  let j := (buffer f).blocks.size
  have noOp : Method.release q t = q := by
    have gone : q.blocks[t]? = some none := dead f a n
    cases h : q.blocks.size <;> simp [Method.release,Memory.expire,h,Memory.retire,gone]
  have scopes : (afterRange f a n).scopes = (returned f a n).scopes := rfl
  unfold Memory.leave
  rw [scopes,bindings]
  change Method.release (Method.release q t) j = _
  rw [noOp]
  have current : q.blocks[j]? = some (some (Site.result a.full a.d.elem)) := storage _ _ _
  have plain : Dynamic.Plain (Site.result a.full a.d.elem) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [Method.release,current]
  exact plain.expire current

theorem drained {out : Memory} (released : out = Dynamic.released (outside f a n) (buffer f).blocks.size) :
    out.scopes = [{}] ∧
      (∀ (j : Nat) b, out.blocks[j]? ≠ some (some b)) := by
  rw [released]
  refine ⟨rfl,?_⟩
  intro j b
  by_cases eq : j = (buffer f).blocks.size
  · subst j
    rw [Dynamic.released_at (show (outside f a n).blocks[(buffer f).blocks.size]? = _
      from storage f a n)]
    simp
  rw [Dynamic.released_other _ eq]
  have h := Changes.holes (initialized f a) (4+n) (fun _ => False)
  intro live
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  by_cases low : j < (initialized f a).blocks.size
  · have earlier := (Object.holes_at low (4+n)).symm.trans live
    simp only [initialized,Site.after,Site.install,Array.size_push] at low
    have zero : j = 0 := by have s : (buffer f).blocks.size = 1 := rfl; omega
    subst j
    cases earlier
  · have gone := h.retired j (Nat.le_of_not_lt low) lt
    cases gone.symm.trans live

variable {f a n}

theorem retireArray (ok : Conditions f a) :
    heap γ (afterRange f a n) ∗ values γ ok.window 0 a.full ∗
      owner γ (buffer f).blocks.size .auto a.d.elem a.full.length ⊢
      |==> heap γ (afterRange f a n).leave := by
  let s := buffer f
  have live := storage f a n
  have alloc : Allocation (afterRange f a n) s.blocks.size (Site.result a.full a.d.elem)
      .auto a.d.elem (a.full.map Value.num).length := by
    rw [List.length_map]
    exact ⟨Nat.one_ne_zero,live,rfl,rfl,rfl⟩
  have retire := retire_region (γ := γ) (g := 0) alloc (out := (afterRange f a n).leave)
    (by rw [clean]; exact Dynamic.released_at live)
    (fun j ne => by rw [clean]; exact Dynamic.released_other _ ne)
    (by rw [clean]; rfl)
  rw [List.length_map] at retire
  change iprop(heap γ (afterRange f a n) ∗ region γ ⟨s.blocks.size,0⟩ 0 a.d.elem
    (a.full.map Value.num) ∗ owner γ s.blocks.size .auto a.d.elem a.full.length ⊢ _)
  iintro ⟨W,H,O⟩
  iapply retire $$ [$W $O $H]

end Theseus.Library.Search.Caller
