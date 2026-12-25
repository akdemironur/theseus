import Theseus.Library.Unique.Construction
import Theseus.Library.Initializer

/-! Constructor entry shares the ordinary method frame. A receiver may
designate a constructing object while its data member is still reserved. -/
namespace Theseus.Library.Unique.Fresh
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {m : Memory} {arg : Method.Arg} {fn : String}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat} {e : Expr}

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register dtorName (.loc f.loc) :: .initLocal i f.binding f.loc :: k

def returnTo (f : Fresh) (i : Info) (fn : String) (k : Code) : Code :=
  .endCall fn .void :: .barrier :: .drop :: f.next i k

def fieldTail (f : Fresh) (i : Info) (fn : String) (k : Code) : Code :=
  .exec (.block []) :: f.returnTo i fn k

theorem launch (link : Header.Linked library p) (h : Pending f m) (type : i.ty = ty)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver :: arg.params,.void,Source.ctor e,true⟩)
    (name : fn = emptyName ∨ fn = adoptName ∨ fn = moveName)
    (hd : gather order stack = (arg.values,vs)) (valid : arg.valid (f.started m))
    (room : m.blocks.size + 1 + arg.cost ≤ 2^31) :
    To p (.live (.construct i fn order :: .initLocal i f.binding f.loc :: k) stack m)
      (.live (.exec (.fieldInit Source.data e) :: f.fieldTail i fn k) vs
        (Method.frame cls f.loc arg (f.started m))) := by
  have elem : (f.started m).element f.loc = .ok (f.building m) :=
    h.stage_element _
  have clsName : (f.started m).recordName (.ptr f.loc) = .ok cls := by
    simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,elem,
      Bind.bind,Except.bind,Pure.pure,Except.pure,show (f.building m).elements = none from rfl]
    rfl
  have address : (f.started m).address (.loc f.loc) = .ok (.ptr f.loc) := by
    simp only [Memory.address,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have body : constructorBody p i fn Source.record (.loc f.loc) arg.values
      vs (f.next i k) (f.started m) =
      .ok (.live (.exec (Source.ctor e) :: f.returnTo i fn k) vs
        (Method.frame cls f.loc arg (f.started m))) := by
    have enter := Method.enterFunction_eq (cls := cls) (a := f.loc) (arg := arg) (m := f.started m)
      (k := .drop :: f.next i k) (setup := []) (vs := vs) defn h.runtime
      (by rw [Pending.started_size]; exact room) valid clsName
    rcases name with rfl | rfl | rfl
    all_goals
      simp only [constructorBody,show rowSetup i (.loc f.loc) Source.record.fields (f.started m) =
        .ok [] from rfl,address,Bind.bind,Except.bind]
      exact enter
  refine To.step (u := .live (.exec (Source.ctor e) :: f.returnTo i fn k) vs
      (Method.frame cls f.loc arg (f.started m))) ?_ rfl Arguments.seq
  change [constructObject p i fn order (.initLocal i f.binding f.loc :: k) stack m false] = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [Source.record_def link,hd]
  change [checked i ((m.beginRecord Source.record.fields (some ty) p.records none
    none false (some f.loc)).bind (fun result => constructorBody p i fn Source.record
      result.2 arg.values vs (.register dtorName result.2 ::
        .initLocal i f.binding f.loc :: k) result.1))] = _
  rw [h.beginRecord (by omega)]
  exact congrArg (fun result => [checked i result]) body

/-! Initialize the reserved data member under a constructor frame.
A nested initializer can return with expired call slots at the tail. -/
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
