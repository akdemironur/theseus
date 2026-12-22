import WideDestroy

/-! Construct two real scalar members in declaration order and register
    the automatic object only after both initialization steps succeed. -/
namespace OwnerReset.Wide
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework (Extension overwrite)
open OwnerDestroy (dropB)

def raw : Block :=
  {storage := .auto, size := 1, ty := some binding.ty, fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some binding.id}
def reserved (m : Memory) : Memory := ⟨m.blocks.push (some raw),named m :: m.scopes⟩

namespace Init
def hole (m : Memory) (t : Ty) (n : Nat) : Block :=
  {storage := .member, phase := .reserved, ty := some t, size := 1
   fill := .uninit, cells := ∅, position := some (m.blocks.size,n)}
def scratch (m : Memory) (x y : Block) : Memory :=
  ⟨((m.blocks.push (some ((temp m).header .constructing))).push (some x)).push (some y),
    named m :: m.scopes⟩
def start (m : Memory) := scratch m (hole m .int 0) (hole m (.ptr .int) 8)
def tagged (m : Memory) := scratch m (temp m).flag (hole m (.ptr .int) 8)
def finish (m : Memory) (q : Unique.Point) := scratch m (temp m).flag ((temp m).image q)
def arg (q : Unique.Point) := Method.Arg.pointer "d0" (Unique.pointAddr q)
abbrev frame (m : Memory) (q : Unique.Point) (u : Memory) :=
  Method.frame cls (temp m).loc (arg q) u
def resume (m : Memory) (i : Info) (k : Code) : Code :=
  .register dropB.call.key (.loc (temp m).loc) :: .initLocal i binding (temp m).loc :: k
def tail (m : Memory) (i : Info) (k : Code) : Code :=
  .exec (.block []) :: .endCall adopt.key .void :: .barrier :: .drop :: resume m i k

variable {p : Program} {m : Memory} {q : Unique.Point} {k : Code} {vs : Stack}
  {l : Labels} {ss : List Stmt} {x y : Block} {i : Info}

theorem size (m : Memory) (x y : Block) :
    (scratch m x y).blocks.size = m.blocks.size+3 := by simp [scratch]

theorem active (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    Method.Direct (scratch m x y) (temp m).loc ((temp m).header .constructing) cls := by
  refine ⟨nz,?_,Nat.zero_lt_succ 0,rfl,.inr (.inr rfl),rfl,rfl,rfl,rt⟩
  simp [scratch,Site.loc,temp,Array.getElem?_push,show m.blocks.size ≠ m.blocks.size+2 by omega]

theorem shape (p : Program) : Memory.layout p.records (p.records.length+1) layout.fields =
      .ok ⟨16,8,[(0,4),(8,8)]⟩ := rfl

theorem beginRecord (p : Program) (nz : m.blocks.size ≠ 0) (room : m.blocks.size + 3 ≤ 2^31) :
    (reserved m).beginRecord layout.fields (some (.record cls)) p.records none none false
      (some (temp m).loc) = .ok (start m,.loc (temp m).loc) := by
  have elem : (reserved m).element (temp m).loc = .ok raw := by
    simp [Memory.element,Memory.storageAt,Site.loc,temp,nz,reserved,raw]
  have storage : (reserved m).storageAt (temp m).loc = .ok raw := by
    simp [Memory.storageAt,Site.loc,temp,nz,reserved]
  have held : (reserved m).retainedMember? (some (temp m).loc) = none := by
    simp [Memory.retainedMember?,Site.loc,temp,reserved,raw]
  have sc : (reserved m).scopes = named m :: m.scopes := rfl
  rw [Memory.beginRecord,held]
  simp only [Memory.record,sc,Bind.bind,Except.bind,Pure.pure,Except.pure,shape,
    elem,storage,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have dest : ((temp m).loc.index == 0 && raw.phase == Phase.reserved &&
      raw.ty == some (.record cls) && (raw.storage == Storage.member ||
      (named m).owned.contains (temp m).loc.block)) = true := by
    simp [Site.loc,raw,named,temp,binding]
    exact ⟨rfl,rfl⟩
  rw [ite_eq_left dest]
  let first : Memory := ⟨(reserved m).blocks.push (some (hole m .int 0)),(reserved m).scopes⟩
  have tag : (reserved m).reserveMember .int (m.blocks.size,0) 4 false = .ok (first,(temp m).mark) := by
    have limit : ¬ (reserved m).blocks.size ≥ 2^31 := by simp [reserved]; omega
    simp [Memory.reserveMember,Memory.reserve,limit]
    rw [show (reserved m).blocks.size = m.blocks.size+1 from Array.size_push ..]
    rfl
  have second : first.reserveMember (.ptr .int) (m.blocks.size,8) 8 false =
      .ok (⟨first.blocks.push (some (hole m (.ptr .int) 8)),first.scopes⟩,(temp m).field) := by
    have limit : ¬ first.blocks.size ≥ 2^31 := by simp [first,reserved]; omega
    simp [Memory.reserveMember,Memory.reserve,limit]
    rw [show first.blocks.size = m.blocks.size+2 by simp [first,reserved]]
    rfl
  simp only [layout,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show (temp m).loc.block = m.blocks.size by rfl,
    intField,ptrField,tag,second,
    show Memory.isBaseSlot ⟨tagId,.int,false⟩ = false by rfl,show Memory.isBaseSlot ⟨ptrId,.ptr .int,false⟩ = false by rfl,
    Bool.false_eq_true,↓reduceIte]
  simp [start,scratch,first,reserved,raw,show (Storage.auto == Storage.auto) = true by rfl,
    Array.setIfInBounds,Array.set_push,show m.blocks.size < m.blocks.size+2 by omega,
    show m.blocks.size < m.blocks.size+3 by omega]
  rfl

theorem owner (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (q : Unique.Point) :
    fieldOwner (frame m q (scratch m x y)) none = .ok (.loc (temp m).loc) := by
  let a : Addr := ⟨(scratch m x y).blocks.size,0⟩
  have name : (frame m q (scratch m x y)).lookup "this" = .ok (.loc a) := rfl
  have self : (frame m q (scratch m x y)).blocks[a.block]? =
      some (some (Method.self cls (temp m).loc)) := by
    simp [a,frame,arg,Method.frame,Method.Arg.attach,Array.getElem?_push]
  have read : (frame m q (scratch m x y)).load (.loc a) = .ok (.ptr (temp m).loc) := by
    have ok : a.block ≠ 0 := by simp [a,size]
    simp only [Memory.load,Memory.element,Memory.storageAt,ok,self,↓reduceIte]
    rfl
  have receiver : (frame m q (scratch m x y)).element (temp m).loc =
      .ok ((temp m).header .constructing) :=
    ((Extension.call cls (temp m).loc (arg q)).direct (active nz rt)).element
  simp only [fieldOwner,name,read,Memory.deref,receiver,Bind.bind,Except.bind]
  rfl

theorem install (f : Extension) (t : Ty) (n : Nat) (u : Memory)
    (d : Addr) (nonzero : d.block ≠ 0) (zero : d.index = 0)
    (pre : (scratch m x y).blocks[d.block]? = some (some (hole m t n))) (v : Value)
    (post : overwrite (scratch m x y) d.block (some (OneField.member m.blocks.size n t v)) = u) :
    (f.apply (scratch m x y)).initScalar d v = .ok (f.apply u) := by
  have lt := (Array.getElem?_eq_some_iff.mp pre).choose
  have block := (f.prior _ _ lt).trans pre
  have raw : (f.apply (scratch m x y)).element d = .ok (hole m t n) := by
    simp only [Memory.element,Memory.storageAt,nonzero,block,↓reduceIte,zero]
    rfl
  simp only [Memory.initScalar,raw,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [ite_eq_left (show d.index = 0 ∧ (hole m t n).size = 1 ∧
    (hole m t n).phase = .reserved ∧ (hole m t n).scalarPrefix = none from ⟨zero,rfl,rfl,rfl⟩)]
  rw [zero]
  exact congrArg Except.ok ((f.commute _ _ _ lt).trans (congrArg f.apply post))

theorem storeTag (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    To p (.live (.initField i none intField :: k) (.num 0 :: vs) (frame m q (start m)))
      (.live k vs (frame m q (tagged m))) := by
  let f := Extension.call cls (temp m).loc (arg q)
  have sel := (f.direct (active (x := hole m .int 0) (y := hole m (.ptr .int) 8) nz rt)).member
    (id := tagId) (f := ⟨tagId,false,some (temp m).mark,0⟩) rfl rfl
  have result : (f.apply (start m)).initScalar (temp m).mark (.num 0) = .ok (f.apply (tagged m)) := by
    refine install f .int 0 _ _ (Nat.succ_ne_zero _) rfl ?_ _ ?_
    · simp only [scratch,Site.mark,temp,Array.getElem?_push,Array.size_push,↓reduceIte]
      simp
    · simp [overwrite,scratch,tagged,Site.mark,temp,Array.setIfInBounds,Array.set_push]
      rfl
  have write : (f.apply (start m)).initField (.loc (temp m).loc) intField (.num 0) =
      .ok (f.apply (tagged m)) := by
    change (f.apply (start m)).member (.loc (temp m).loc) tagId = .ok (.loc (temp m).mark) at sel
    simp only [Memory.initField,intField,sel,result,Bind.bind,Except.bind]
    rfl
  refine Segment.one ?_ rfl
  change [initializeField i none intField k (.num 0 :: vs) (f.apply (start m))] = _
  simp [initializeField,pop,Theseus.checked,show fieldOwner (f.apply (start m)) none = _ from
    owner nz rt q,write,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem storePtr (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    To p (.live (.initField i none ptrField :: k) (Unique.ptr q :: vs) (frame m q (tagged m)))
      (.live k vs (frame m q (finish m q))) := by
  let f := Extension.call cls (temp m).loc (arg q)
  have sel := (f.direct (active (x := (temp m).flag) (y := hole m (.ptr .int) 8) nz rt)).member
    (id := ptrId) (f := ⟨ptrId,false,some (temp m).field,8⟩) rfl rfl
  have result : (f.apply (tagged m)).initScalar (temp m).field (Unique.ptr q) =
      .ok (f.apply (finish m q)) := by
    refine install f (.ptr .int) 8 _ _ (Nat.succ_ne_zero _) rfl ?_ _ ?_
    · simp only [scratch,Site.field,Site.member,temp,Array.getElem?_push,Array.size_push,↓reduceIte]
    · simp [overwrite,scratch,finish,Site.field,Site.member,temp,Array.setIfInBounds,Array.set_push]
      rfl
  have write : (f.apply (tagged m)).initField (.loc (temp m).loc) ptrField (Unique.ptr q) =
      .ok (f.apply (finish m q)) := by
    change (f.apply (tagged m)).member (.loc (temp m).loc) ptrId = .ok (.loc (temp m).field) at sel
    simp only [Memory.initField,ptrField,sel,result,Bind.bind,Except.bind]
    rfl
  refine Segment.one ?_ (by cases q <;> rfl)
  change [initializeField i none ptrField k (Unique.ptr q :: vs) (f.apply (tagged m))] = _
  simp [initializeField,pop,Theseus.checked,show fieldOwner (f.apply (tagged m)) none = _ from
    owner nz rt q,write,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

end Init
end OwnerReset.Wide
