import Theseus.Applications.SeekClient.Start
import Theseus.Library.LocalRetire

/-! Discharge every outstanding array and range ticket and check the
store before main returns. This is a live-state fact, independent of
the final return value. -/
noncomputable section
namespace Theseus.Applications.SeekClient
open Library Library.Search Library.Search.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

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

theorem reclaimed :
    (afterRange f a n).leave.scopes = [{}] ∧
      (∀ (j : Nat) b, (afterRange f a n).leave.blocks[j]? ≠ some (some b)) := by
  rw [clean]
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

variable {f a n} {p : Program} {γ : GName}

theorem cleanup (ok : Conditions f a) :
    heap γ (returned f a n) ∗ values γ ok.window 0 a.full ∗ receipts γ f a ⊢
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
  have collect : heap γ (returned f a n) ∗ tickets γ ((descriptor f a).owned a.d a.request) ⊢
      |==> heap γ (afterRange f a n) := RangeSite.collect rfl
  unfold receipts
  change iprop(heap γ (returned f a n) ∗ region γ ⟨s.blocks.size,0⟩ 0 a.d.elem
    (a.full.map Value.num) ∗ owner γ s.blocks.size .auto a.d.elem a.full.length ∗ _ ⊢ _)
  iintro ⟨W,H,O,T⟩
  imod collect $$ [$W $T] with W
  iapply retire $$ [$W $O $H]

end Theseus.Applications.SeekClient
