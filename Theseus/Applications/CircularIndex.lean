import Theseus.Applications.CircularCounter

/-! The loop index is disjoint from the borrow. Its storage is released
    before entry to the caller continuation. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

structure Filling (f : Counter) (n j : Nat) (m : Memory) : Prop where
  listing : m.scopes =
    [{names := [(f.t,⟨j,0⟩)],owned := [j]},(fresh f.u f.o n).scheduled,{}]
  distinct : f.o ≠ f.t
  index : Scalar j m
  covers : Covers f.u f.o n [j] m

def carried (f : Counter) (V : View) (γ : GName) (n j : Nat) (xs : List Int) (x : Int) :=
  iprop(V.own (fresh f.u f.o n).site n γ xs ∗ integer γ ⟨j,0⟩ 0 x ∗
    owner γ 1 .auto .int n ∗ owner γ j .auto .int 1)

variable {f : Counter} {p : Program} {V : View} {A : Attachment} {m out : Memory}
  {n j d : Nat} {W : Nat → Prop} {k : Code} {vs : Stack}

theorem Filling.after (h : Filling f n j m) (step : Changes m out d W) : Filling f n j out :=
  ⟨step.scopes.trans h.listing,h.distinct,h.index.after step,h.covers.after step⟩

theorem Filling.name (h : Filling f n j m) : m.lookup f.t = .ok (.loc ⟨j,0⟩) := by
  simp [Memory.lookup,h.listing,List.lookup]; rfl

theorem Filling.ring (h : Filling f n j m) : m.lookup f.o = .ok (.loc (fresh f.u f.o n).site.loc) := by
  simp [Memory.lookup,h.listing,List.lookup,beq_eq_false_iff_ne.mpr h.distinct,Fresh.scheduled,fresh]; rfl

theorem Filling.outside (h : Filling f n j m) : (fresh f.u f.o n).site.outside ⟨j,0⟩ := by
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

def finished (f : Counter) (n j : Nat) (m : Memory) : Memory :=
  ⟨(Dynamic.released m j).blocks,[(fresh f.u f.o n).scheduled,{}]⟩

theorem Filling.leave (h : Filling f n j m) :
    To p (.live (.leave :: k) vs m) (.live k vs (finished f n j m)) := by
  obtain ⟨b,hb,good,_⟩ := h.index.active
  obtain ⟨⟨storage,whole,elements,pending,fields⟩,_⟩ := good
  have lt := h.index.lt
  have retire : Memory.retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ _ => simp [Memory.retire,hb,whole,elements,pending,fields]
  have closed : m.leave = finished f n j m := by
    cases b
    simp at storage
    subst storage
    simp [Memory.leave,h.listing,hb,Memory.expire,retire,finished,Dynamic.released]
  rw [← closed]
  exact To.leave (by simp [Memory.actions,h.listing,Memory.interleaveExits])

theorem Filling.close (h : Filling f n j m) : Base f.u f.o n (finished f n j m) :=
  ⟨rfl,fun i b hb => (h.covers.retire h.index i b hb).resolve_left (by simp)⟩

theorem Filling.keep (h : Filling f n j m) (recover : Recover V A)
    (held : A.held (fresh f.u f.o n) m) (live : V.live (fresh f.u f.o n).site n m) :
    A.held (fresh f.u f.o n) (finished f n j m) ∧ V.live (fresh f.u f.o n).site n (finished f n j m) :=
  Circular.keep recover held live (fun _ le =>
    Dynamic.released_other _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt le h.index.away))) rfl

end Theseus.Applications.Circular.Loops
