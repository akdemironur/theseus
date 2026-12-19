import Theseus.Library.Ring.WeightedSource
import Theseus.Library.ReservedInt

/-! In the insertion loop the lvalue argument is one active automatic
int outside all borrowed storage. The body owns no additional locals. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Weighted
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Filling (n j : Nat) (m : Memory) : Prop where
  listing : m.scopes =
    [{names := [("d18",⟨j,0⟩)],owned := [j]},(fresh n).scheduled,{}]
  index : Scalar j m
  covers : Covers n [j] m

def carried (V : View) (γ : GName) (n j : Nat) (xs : List Int) (x : Int) :=
  iprop(V.own (fresh n).site n γ xs ∗ integer γ ⟨j,0⟩ 0 x ∗
    owner γ 1 .auto .int n ∗ owner γ j .auto .int 1)

variable {p : Program} {V : View} {A : Attachment} {m out : Memory}
  {n j d : Nat} {W : Nat → Prop} {k : Code} {vs : Stack}

theorem Filling.after (h : Filling n j m) (step : Changes m out d W) : Filling n j out :=
  ⟨step.scopes.trans h.listing,h.index.after step,h.covers.after step⟩

theorem Filling.name (h : Filling n j m) : m.lookup "d18" = .ok (.loc ⟨j,0⟩) := by
  simp only [Memory.lookup,h.listing]; rfl

theorem Filling.ring (h : Filling n j m) : m.lookup "d17" = .ok (.loc (fresh n).site.loc) := by
  simp only [Memory.lookup,h.listing]; rfl

theorem Filling.outside (h : Filling n j m) : (fresh n).site.outside ⟨j,0⟩ := by
  have hi := h.index.away
  change j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 7 ∧ j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 8
  omega

def restoreScope (m out : Memory) : Memory := ⟨out.blocks,m.scopes⟩

theorem scopesRestored (step : Changes m.enter out d W) :
    Changes m (restoreScope m out) d W :=
  ⟨rfl,step.size,step.retired,step.dead,step.shape,step.same⟩

theorem closeBody (step : Changes m.enter out d W) :
    To p (.live (.leave :: k) vs out) (.live k vs (restoreScope m out)) := by
  have empty : out.actions = [] := by simp [Memory.actions,step.scopes,Memory.enter,
    Memory.interleaveExits]
  have same : out.leave = restoreScope m out := by
    simp [Memory.leave,step.scopes,Memory.enter,restoreScope]
  rw [← same]
  exact To.leave empty

def finished (n j : Nat) (m : Memory) : Memory :=
  ⟨(Dynamic.released m j).blocks,[(fresh n).scheduled,{}]⟩

theorem Filling.leave (h : Filling n j m) :
    To p (.live (.leave :: k) vs m) (.live k vs (finished n j m)) := by
  obtain ⟨b,hb,good,_⟩ := h.index.active
  obtain ⟨⟨storage,whole,elements,pending,fields⟩,_⟩ := good
  have lt := h.index.lt
  have retire : Memory.retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ _ => simp [Memory.retire,hb,whole,elements,pending,fields]
  have closed : m.leave = finished n j m := by
    cases b
    simp at storage
    subst storage
    simp [Memory.leave,h.listing,hb,Memory.expire,retire,finished,Dynamic.released]
  rw [← closed]
  exact To.leave (by simp [Memory.actions,h.listing,Memory.interleaveExits])

theorem Filling.close (h : Filling n j m) : Context n (finished n j m) :=
  ⟨rfl,fun i b hb => (h.covers.retire h.index i b hb).resolve_left (by simp)⟩

theorem Filling.keep (h : Filling n j m) (recover : Recover V A)
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m) :
    A.held (fresh n) (finished n j m) ∧ V.live (fresh n).site n (finished n j m) :=
  Client.keep recover held live (fun _ le =>
    Dynamic.released_other _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt le h.index.away))) rfl

end Theseus.Library.Ring.Client.Weighted
