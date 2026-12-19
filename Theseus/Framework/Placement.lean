import Theseus.Framework.Destination

/-! Materialize one pointer member in a reserved destination. The initializer
can invoke a function before writing the member. Its expired stack slots are
retained in program order, including while installing the member. -/
namespace Theseus.Framework.Destination
open Library.OneField Library.Method Logic Logic.Indexed

variable {d : Destination} {m : Memory} {p : Program} {arg : Arg} {fn : String}
  {e : Expr} {n : Nat} {vs stack : Stack} {k : Code} {order : List Nat} {i : Info}

def resume (d : Destination) (i : Info) (k : Code) : Code :=
  .register d.destructor (.loc d.loc) :: .initLocal i d.binding d.loc :: k

def finish (d : Destination) (i : Info) (fn : String) (k : Code) : Code :=
  .exec (.block []) :: .endCall fn .void :: .barrier :: .drop :: d.resume i k

def context (d : Destination) (arg : Arg) (n : Nat) : Extension :=
  (Extension.call d.cls d.loc arg).thenDo (.holes n)

def source (d : Destination) (e : Expr) : Stmt := .seq [.fieldInit d.memberName e,.block []]

structure Constructor (d : Destination) (p : Program) (fn : String) (arg : Arg) (e : Expr) : Prop where
  code : p.funcs.find? (·.name == fn) =
    some ⟨fn,⟨"this",.ptr (.record d.cls),false⟩ :: arg.params,.void,d.source e,true⟩
  layout : p.records.find? (·.name == d.cls) = some d.record
  abi : Memory.layout p.records (p.records.length+1) d.record.fields = .ok ⟨8,8,[(0,8)]⟩
  field : Memory.isBaseSlot d.memberName = false
  explicit : (match fn.toList with | '{' :: '}' :: cs => String.ofList cs | _ => fn) = fn
  named : fn.isEmpty = false
  notMain : fn ≠ "main"
  distinct : arg.distinct
  simple : ∀ k vs m, evalField none d.memberName e k vs m =
    .live (.eval e :: .initField e.info none d.memberName :: k) vs m

theorem Constructor.startup (defn : d.Constructor p fn arg e) (h : d.Reserved m)
    (ty : i.ty = .record d.cls) (args : gather order stack = (arg.values,vs))
    (valid : arg.valid (d.start m)) (room : m.blocks.size + 1 + arg.cost ≤ 2^31) :
    To p (.live (.construct i fn order :: .initLocal i d.binding d.loc :: k) stack m)
      (.live (.eval e :: .initField e.info none d.memberName :: d.finish i fn k) vs
        (frame d.cls d.loc arg (d.start m))) := by
  have call := enterFunction_eq (arg := arg) (k := .drop :: d.resume i k) (setup := [])
    (vs := vs) defn.code h.direct.runtime (by rw [size]; exact room) valid h.direct.recordName
  have enter : constructorBody p i fn d.record (.loc d.loc) arg.values vs
      (d.resume i k) (d.start m) = .ok (.live
        (.exec (d.source e) :: .endCall fn .void :: .barrier :: .drop :: d.resume i k)
        vs (frame d.cls d.loc arg (d.start m))) := by
    simp only [constructorBody,show rowSetup i (.loc d.loc) d.record.fields (d.start m) =
      .ok [] by rfl,h.direct.address,Bind.bind,Except.bind]
    have plain := defn.explicit
    generalize fn.toList = cs at plain ⊢
    split at plain
    · simp only [plain,defn.named,Bool.false_eq_true,↓reduceIte]
      exact call
    · simp only [defn.named,Bool.false_eq_true,↓reduceIte]
      exact call
  refine To.step (u := .live (.exec (d.source e) :: .endCall fn .void :: .barrier :: .drop ::
      d.resume i k) vs (frame d.cls d.loc arg (d.start m))) ?_ rfl ?_
  · change [constructObject p i fn order (.initLocal i d.binding d.loc :: k) stack m false] = _
    simp only [constructObject,ty,defn.layout,args]
    change [Theseus.checked i ((m.beginRecord d.record.fields (some (.record d.cls)) p.records
      none none false (some d.loc)).bind (fun next => constructorBody p i fn d.record next.2
        arg.values vs (.register d.destructor next.2 :: .initLocal i d.binding d.loc :: k) next.1))] = _
    rw [h.beginRecord defn.field defn.abi (by omega)]
    exact congrArg (fun t => [Theseus.checked i t]) enter
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.evalField none d.memberName e :: d.finish i fn k) vs
    (frame d.cls d.loc arg (d.start m))) rfl rfl ?_
  exact Segment.one (congrArg (fun t => [t]) (defn.simple _ _ _)) rfl

namespace Reserved

theorem owner (h : d.Reserved m) (free : arg.distinct) :
    fieldOwner ((d.context arg n).apply (d.start m)) none = .ok (.loc d.loc) := by
  let base := frame d.cls d.loc arg (d.start m)
  let a : Addr := ⟨(d.start m).blocks.size,0⟩
  have name : (padded base n).lookup "this" = .ok (.loc a) := by
    cases arg <;> simp only [Arg.distinct] at free
    · rfl
    all_goals
      simp [padded,base,frame,Library.Method.scope,Arg.names,Memory.lookup,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm free)]
      rfl
  have self : base.blocks[a.block]? = some (some (Library.Method.self d.cls d.loc)) := by
    cases arg <;> simp [a,base,frame,Arg.attach,Array.getElem?_push]
  have read : (padded base n).load (.loc a) = .ok (.ptr d.loc) := by
    have atSelf := ((Extension.holes n).prior _ _
      (Array.getElem?_eq_some_iff.mp self).choose).trans self
    have nz : a.block ≠ 0 := by simp [a,size]
    change ((Extension.holes n).apply base).load _ = _
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,atSelf,↓reduceIte]
    rfl
  have receiver : (padded base n).element d.loc =
      .ok ((d.site m).header .constructing) := ((d.context arg n).direct h.direct).element
  change fieldOwner (padded base n) none = _
  simp only [fieldOwner,name,read,Memory.deref,receiver,Bind.bind,Except.bind]
  rfl

theorem install (h : d.Reserved m) (f : Extension) (v : Value) :
    (f.apply (d.start m)).initScalar (d.site m).field v = .ok (f.apply (d.initialized m v)) := by
  have lt : m.blocks.size < (d.start m).blocks.size := by rw [size]; omega
  have block : (f.apply (d.start m)).blocks[(d.site m).field.block]? = some (some d.placeholder) :=
    (f.prior _ _ lt).trans (by simp only [start,provisional,Array.getElem?_push,Array.size_setIfInBounds,↓reduceIte])
  have raw : (f.apply (d.start m)).element (d.site m).field = .ok d.placeholder := by
    have nz : (d.site m).field.block ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h.bound)
    simp only [Memory.element,Memory.storageAt,nz,block,↓reduceIte]
    rfl
  let image := member d.root 0 (.ptr d.pointee) v
  have put : overwrite (d.start m) m.blocks.size (some image) = d.initialized m v := by
    simp [overwrite,start,initialized,provisional,Array.setIfInBounds,Array.set_push,image,h.bound]
  simp only [Memory.initScalar,raw,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [ite_eq_left (show (d.site m).field.index = 0 ∧ d.placeholder.size = 1 ∧
    d.placeholder.phase = .reserved ∧ d.placeholder.scalarPrefix = none from ⟨rfl,rfl,rfl,rfl⟩)]
  exact congrArg Except.ok ((f.commute _ _ _ lt).trans (congrArg f.apply put))

theorem store (h : d.Reserved m) (free : arg.distinct) (x : Addr) :
    To p (.live (.initField i none d.memberName :: k) (.ptr x :: vs)
      ((d.context arg n).apply (d.start m)))
      (.live k vs ((d.context arg n).apply (d.initialized m (.ptr x)))) := by
  let f := d.context arg n
  have select := (f.direct h.direct).member (id := d.fieldId)
    (f := ⟨d.fieldId,false,some (d.site m).field,0⟩) (by simp [Site.header,site]) rfl
  have write : (f.apply (d.start m)).initField (.loc d.loc) d.memberName (.ptr x) =
      .ok (f.apply (d.initialized m (.ptr x))) := by
    simp only [Memory.initField,memberName,select,h.install,Bind.bind,Except.bind]
    rfl
  refine Segment.one ?_ rfl
  change [initializeField i none d.memberName k (.ptr x :: vs) (f.apply (d.start m))] = _
  simp [initializeField,pop,Theseus.checked,h.owner free,write,Bind.bind,Except.bind,Pure.pure,
    Except.pure,f]

end Reserved
end Theseus.Framework.Destination
