import DynamicExit

noncomputable section
namespace Transfer.Dynamic.End
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris Iris.BI
local bi (IProp CppGF)

def afterLeft (m : Memory) (s : Item) := dropped (ending m s) (ref s.model.1)
def afterRight (m : Memory) (s : Item) := dropped (afterLeft m s) (ref s.model.2)
def gone (m : Memory) (s : Item) := retired (padded (afterRight m s) 1) s

variable {p : Program} {m : Memory} {s : Item} {j : Nat}

theorem releaseLeft (h : Live m s) :
    Disposable (ending m s) false .int 1 (ref s.model.1) := by
  apply h.lower.ok.transport
  intro j eq _
  have lt := (h.lower.data eq).1
  simp [ending,OneField.replace,show s.root ≠ j by omega]

theorem releaseRight (h : Live m s) :
    Disposable (afterLeft m s) false .int 1 (ref s.model.2) := by
  apply h.upper.ok.transport
  intro j eq _
  have lt := (h.upper.data eq).1
  rw [afterLeft,dropped_other _ (fun lower => h.different lower eq)]
  simp [ending,OneField.replace,show s.root ≠ j by omega]

theorem root (h : Live m s) :
    (ending m s).blocks[s.root]? = some (some (header s .destroying)) := by
  simp [ending,OneField.replace,(Array.getElem?_eq_some_iff.mp h.root).choose]

theorem left (h : Live m s) : Left (ending m s) s .destroying := by
  refine ⟨⟨h.nz,root h,Nat.zero_lt_one,rfl,.inr (.inl rfl),rfl,rfl,rfl,h.rt⟩,
    ⟨⟨leftName,false,some (loc (s.root+1)),0⟩,rfl,rfl⟩,h.first.cell.transport ?_ h.rt⟩
  simp [loc,ending,OneField.replace]

theorem preserve (h : Live m s) (le : j ≤ s.root+2) :
    (afterLeft m s).blocks[j]? = (ending m s).blocks[j]? :=
  dropped_other _ (fun eq => Nat.not_le.mpr (h.lower.data eq).1 le)

theorem right (h : Live m s) : Right (afterLeft m s) s .destroying := by
  have rt : (afterLeft m s).constantFloor = none := dropped_runtime (m := ending m s) h.rt _
  refine ⟨⟨h.nz,(preserve h (by simp [loc])).trans (root h),Nat.zero_lt_one,rfl,.inr (.inl rfl),rfl,rfl,rfl,rt⟩,
    ⟨⟨rightName,false,some (loc (s.root+2)),8⟩,rfl,rfl⟩,h.last.cell.transport ?_ rt⟩
  rw [loc,preserve h (by simp)]
  simp [ending,OneField.replace]

theorem remaining : (afterRight m s).blocks.size = m.blocks.size := by
  simp [afterRight,afterLeft,dropped_size,ending,OneField.replace]

theorem unchanged (h : Live m s) (le : j ≤ s.root+2) :
    (padded (afterRight m s) 1).blocks[j]? = (ending m s).blocks[j]? := by
  have lt : j < (afterRight m s).blocks.size := by
    rw [remaining]
    exact Nat.lt_of_le_of_lt le (Array.getElem?_eq_some_iff.mp h.right).choose
  exact (Object.holes_at lt 1).trans ((dropped_other _
    (fun eq => Nat.not_le.mpr (h.upper.data eq).1 le)).trans (preserve h le))

theorem cease (link : Header.Linked library p) (h : Live m s) (room : m.blocks.size+1 ≤ 2^31) :
    Dispose p shape.dtor (.loc (loc s.root)) m (gone m s)
      [.entered ⟨loc s.root,0,shape.dtor⟩] := by
  let d := destructor.link link
  suffices ∀ {ss : List Stmt},
      d.fn = ⟨shape.dtor,[⟨"this",.ptr (.record shape.name),false⟩],.void,.seq [.block ss],true⟩ →
      MethodBody d shape.name (loc s.root) .none .none ss (ending m s) (afterRight m s) .unit 1 →
      Dispose p shape.dtor (.loc (loc s.root)) m (gone m s)
        [.entered ⟨loc s.root,0,shape.dtor⟩] by
    apply this rfl
    refine MethodBody.delete (releaseLeft h) (fun _ => rfl)
      (MemberSlot.read (left h) (arg := .none) (localPtr := .none) trivial trivial (by intro e; cases e)) ?_
    refine MethodBody.delete (releaseRight h) (fun _ => rfl)
      (MemberSlot.read (right h) (arg := .none) (localPtr := .none) trivial trivial (by intro e; cases e)) ?_
    exact MethodBody.fall rfl (by change shape.dtor ≠ "main"; decide)
  intro ss shapeEq run k vs
  have defn := d.found
  rw [shapeEq] at defn
  refine (enter defn rfl h.nz h.root h.rt room).trans (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  have path := run (tail s k) vs
  rw [shapeEq] at path
  refine path.trans (Segment.one rfl rfl |>.trans ?_)
  refine (teardown ((unchanged h (by omega)).trans (root h))
    ((unchanged h (by omega)).trans (left h).cell.present)
    ((unchanged h (by omega)).trans ?_)).trans (Segment.one rfl rfl)
  simp [ending,OneField.replace,h.right]

theorem gone_size : (gone m s).blocks.size = m.blocks.size + 1 := by
  simp [gone, retired,finishBoth,finishRight,OneField.replace,
    show ∀ m, (padded m 1).blocks.size = m.blocks.size+1 from fun m => Object.holes_size m.blocks 1, remaining]

theorem beyond (away : j ≠ s.root) (l : j ≠ s.root+1) (r : j ≠ s.root+2) :
    (gone m s).blocks[j]? = (padded (afterRight m s) 1).blocks[j]? := by
  simp [gone,retired,finishBoth,finishRight,OneField.replace,Ne.symm away,Ne.symm l,Ne.symm r]

theorem outside (n : j < m.blocks.size) (away : j ≠ s.root) (l : j ≠ s.root+1) (r : j ≠ s.root+2) :
    (gone m s).blocks[j]? = (afterRight m s).blocks[j]? :=
  (beyond away l r).trans (Object.holes_at (by rwa [remaining]) 1)

theorem goneScopes : (gone m s).scopes = m.scopes := by
  simp only [gone,retired,finishBoth,finishRight,OneField.replace,padded,
    afterRight,afterLeft,dropped_scopes,ending]

theorem exhausted (h : Live m s) : Expired m (gone m s) 1 (owns s) := by
  have bound := (Array.getElem?_eq_some_iff.mp h.right).choose
  have len : (padded (afterRight m s) 1).blocks.size = m.blocks.size+1 :=
    (Object.holes_size (afterRight m s).blocks 1).trans (by rw [remaining])
  refine ⟨goneScopes,gone_size,?_,?_,?_⟩
  · intro j own
    have lt := h.lt own
    rcases own with rfl|rfl|rfl|lower|upper
    · simp [gone,retired,finishBoth,finishRight,OneField.replace,len,show s.root < m.blocks.size+1 by omega]
    · simp [gone,retired,finishBoth,finishRight,OneField.replace,len,show s.root+1 < m.blocks.size+1 by omega]
    · simp [gone,retired,finishBoth,finishRight,OneField.replace,len,show s.root+2 < m.blocks.size+1 by omega]
    · have fresh := (h.lower.data lower).1
      rw [outside (j := j) (s := s) lt (by omega) (by omega) (by omega),afterRight,dropped_other _ (h.different lower)]
      exact (releaseLeft h).expired lower
    · have fresh := (h.upper.data upper).1
      rw [outside (j := j) (s := s) lt (by omega) (by omega) (by omega)]
      exact (releaseRight h).expired upper
  · intro j lo hi
    rw [gone_size] at hi
    rw [beyond (j := j) (s := s) (by omega) (by omega) (by omega)]
    exact (Changes.holes (afterRight m s) 1 (fun _ => False)).retired j
      (by rwa [remaining]) (by change j < (padded (afterRight m s) 1).blocks.size; rwa [len])
  · intro j n away
    simp only [owns,not_or] at away
    rw [outside n away.1 away.2.1 away.2.2.1,afterRight,dropped_other _ away.2.2.2.2,
      afterLeft,dropped_other _ away.2.2.2.1]
    simp [ending,OneField.replace,Ne.symm away.1]

theorem destroy (link : Header.Linked library p) : WithInt p ledger := by
  constructor
  intro m γ k vs s h room
  change Live m s at h
  have expired := exhausted h
  refine Expired.revoke (cease link h room) expired h.rt h.covers (BIBase.Entails.refl _) ?_
  iintro _
  ipureintro
  exact ⟨rfl,expired.scopes,expired.size,
    (expired.other _ (Array.getElem?_eq_some_iff.mp h.zero).choose h.zeroFree).trans h.zero,
    expired.runtime h.rt, fun _ lt diff => expired.other _ lt (fun mem => diff (owned.mpr mem)),
    fun _ mem => expired.expired _ (owned.mp mem),expired.holes⟩
end Transfer.Dynamic.End
