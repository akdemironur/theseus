import Theseus.Library.Unique.Launch

/-! Initialize the reserved data member under a constructor frame.
A nested initializer can return with expired call slots at the tail. -/
namespace Theseus.Library.Unique.Fresh
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {m : Memory} {arg : Method.Arg}
  {n : Nat} {k : Code} {vs : Stack} {q : Point} {i : Info}

theorem overwrite_holes {bs : Object.StorageMap} {j : Nat} (lt : j < bs.size) (n : Nat)
    (v : Option Block) :
    (Object.holes bs n).setIfInBounds j v = Object.holes (bs.setIfInBounds j v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : j < (Object.holes bs n).size := by rw [Object.holes_size]; omega
    rw [Object.holes,Object.holes,← ih]
    simp [Array.setIfInBounds,Array.set_push,hi,Nat.lt_succ_of_lt hi]

abbrev localFrame (f : Fresh) (m : Memory) (arg : Method.Arg) (n : Nat) :=
  Method.padded (Method.frame cls f.loc arg (f.started m)) n

private theorem frame_prior {j : Nat} (lt : j < (f.started m).blocks.size) :
    (f.localFrame m arg n).blocks[j]? = (f.started m).blocks[j]? := by
  have hi : j < (Method.frame cls f.loc arg (f.started m)).blocks.size := by
    cases arg <;> simp [Method.frame,Method.Arg.attach] <;> omega
  exact (Object.holes_at hi n).trans (Method.prior lt (cls := cls) (a := f.loc) (arg := arg))

private theorem root (h : Pending f m) :
    (f.localFrame m arg n).element f.loc = .ok (f.building m) := by
  have lt := Nat.lt_succ_of_lt h.bound
  have a : (f.localFrame m arg n).blocks[f.bs.size]? = some (some (f.building m)) :=
    (frame_prior (by rw [Pending.started_size]; exact lt)).trans (h.stage_root _)
  simp [Memory.element,Memory.storageAt,loc,h.nz,a,building,Site.header]

private theorem receiver (h : Pending f m) (distinct : arg.distinct) :
    fieldOwner (f.localFrame m arg n) none = .ok (.loc f.loc) := by
  let a : Addr := ⟨(f.started m).blocks.size,0⟩
  have name : (f.localFrame m arg n).lookup "this" = .ok (.loc a) := by
    cases arg <;> simp only [Method.Arg.distinct] at distinct
    · rfl
    all_goals
      simp [localFrame,Method.padded,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,
        List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
      rfl
  have self : (f.localFrame m arg n).blocks[a.block]? = some (some (Method.self cls f.loc)) := by
    have atSelf : (Method.frame cls f.loc arg (f.started m)).blocks[a.block]? =
        some (some (Method.self cls f.loc)) := by
      cases arg <;> simp [a,Method.frame,Method.Arg.attach,Array.getElem?_push]
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp atSelf).choose n).trans atSelf
  have load : (f.localFrame m arg n).load (.loc a) = .ok (.ptr f.loc) := by
    have nz : a.block ≠ 0 := by simp [a,Pending.started_size]
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,self,↓reduceIte]
    rfl
  simp only [fieldOwner,name,load,Memory.deref,root h,Bind.bind,Except.bind]
  rfl

private theorem install (h : Pending f m) (q : Point) :
    (f.localFrame m arg n).initScalar (f.site m).field (ptr q) =
      .ok (Method.padded (Method.frame cls f.loc arg (f.initialized m q)) n) := by
  have raw : (f.started m).blocks[m.blocks.size]? = some (some f.placeholder) := by
    simp only [started,stage,Array.getElem?_push,Array.size_setIfInBounds,↓reduceIte]
  have field : (f.localFrame m arg n).blocks[(f.site m).field.block]? =
      some (some f.placeholder) :=
    (frame_prior (Array.getElem?_eq_some_iff.mp raw).choose).trans raw
  have elem : (f.localFrame m arg n).element (f.site m).field = .ok f.placeholder := by
    have nz : (f.site m).field.block ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h.bound)
    simp only [Memory.element,Memory.storageAt,nz,field,↓reduceIte]
    rfl
  have lt : m.blocks.size < (Method.frame cls f.loc arg (f.started m)).blocks.size := by
    cases arg <;> simp [Method.frame,Method.Arg.attach,Pending.started_size] <;> omega
  simp only [Memory.initScalar,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [ite_eq_left (show (f.site m).field.index = 0 ∧ f.placeholder.size = 1 ∧
    f.placeholder.phase = .reserved ∧ f.placeholder.scalarPrefix = none from ⟨rfl,rfl,rfl,rfl⟩)]
  simp only [localFrame,Method.padded,show (f.site m).field.block = m.blocks.size by rfl,
    overwrite_holes lt]
  cases arg <;> simp (disch := omega) [Method.frame,Method.Arg.attach,started,initialized,stage,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc,h.bound] <;> rfl

theorem store (h : Pending f m) (distinct : arg.distinct) :
    To p (.live (.initField i none Source.data :: k) (ptr q :: vs) (f.localFrame m arg n))
      (.live k vs (Method.padded (Method.frame cls f.loc arg (f.initialized m q)) n)) := by
  have select : (f.localFrame m arg n).member (.loc f.loc) Source.data.id =
      .ok (.loc (f.site m).field) := by
    simp only [Memory.member,Memory.recordAt,root h,Bind.bind,Except.bind]
    rfl
  have write : (f.localFrame m arg n).initField (.loc f.loc) Source.data (ptr q) =
      .ok (Method.padded (Method.frame cls f.loc arg (f.initialized m q)) n) := by
    simp only [Memory.initField,select,install h q,Bind.bind,Except.bind]
    rfl
  refine Segment.one ?_ ?_
  · change [initializeField i none Source.data k (ptr q :: vs) _] = _
    simp [initializeField,pop,checked,receiver h distinct,write,Bind.bind,Except.bind,Pure.pure,
      Except.pure]
  · rw [point_ptr q]
    rfl

end Theseus.Library.Unique.Fresh
