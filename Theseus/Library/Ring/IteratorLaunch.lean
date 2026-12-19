import Theseus.Library.Ring.IteratorFields

/-! Invoke the iterator constructor on the destination of the direct
return. The nested constructor has its own noexcept barrier. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed
variable {f : IteratorResult} {a : Addr} {j : Nat} {p : Program} {k : Code} {vs : Stack}

theorem started_element (nz : f.bs.size ≠ 0) :
    (f.started a).element f.site.loc = .ok (f.rootBlock .constructing) := by
  have lt := f.root_lt
  have pres : (f.started a).blocks[f.site.loc.block]? =
      some (some (f.rootBlock .constructing)) := by
    simp (disch := omega) only [ite_eq_right,started,objects,header,site,
      Array.getElem?_push,Array.size_push,pair_size,rootAt]
  simp only [Memory.element,Memory.storageAt,pres,f.root_nz nz,↓reduceIte]
  rfl

theorem ctor_enter (link : Header.Linked library p) (nz : f.bs.size ≠ 0)
    (runtime : f.before.constantFloor = none) (budget : f.limit) :
    enterFunction p Source.iteratorCtorName [.ptr f.site.loc,.num j,.ptr a] k vs (f.started a) =
      .ok (.live (.exec Source.iteratorCtorBody :: .endCall Source.iteratorCtorName .void ::
        .barrier :: k) vs (f.stage a j false false)) := by
  have room : f.start + 5 ≤ 2^31 := f.cost ▸ budget
  have cls : (f.started a).recordName (.ptr f.site.loc) = .ok iteratorName := by
    simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,started_element nz,
      Bind.bind,Except.bind,Pure.pure,Except.pure,
      show (f.rootBlock .constructing).elements = none from rfl]
    rfl
  have mode : (f.started a).inConstant = false := by
    have ok : (f.started a).constantFloor = none := by
      rcases f with ⟨bs,rest,dest⟩
      cases dest <;> exact runtime
    simp [Memory.inConstant,ok]
  let one : Memory :=
    ⟨(f.started a).blocks.push (some f.self),
      {names := [("this",⟨f.start+2,0⟩)],owned := [f.start+2]} :: f.baseScopes⟩
  let two : Memory :=
    ⟨one.blocks.push (some (indexArg j)),
      {names := [("d3",⟨f.start+3,0⟩),("this",⟨f.start+2,0⟩)],
       owned := [f.start+3,f.start+2]} :: f.baseScopes⟩
  have first : bindParam (f.started a).enter ⟨"this",.ptr (.record iteratorName),false⟩
      (.ptr f.site.loc) = .ok one := by
    have size : (f.started a).enter.blocks.size = f.start + 2 := by
      simp [Memory.enter,started,objects,header,pair_size]
    have bound : ¬ (f.started a).enter.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have second : bindParam one ⟨"d3",.ulong,false⟩ (.num j) = .ok two := by
    have size : one.blocks.size = f.start + 3 := by simp [one,started,objects,header,pair_size]
    have bound : ¬ one.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam two ⟨"d4",.ptr (.record ringName),false⟩ (.ptr a) =
      .ok (f.stage a j false false) := by
    have size : two.blocks.size = f.start + 4 := by simp [two,one,started,objects,header,pair_size]
    have bound : ¬ two.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  simp [enterFunction,Source.iterator_ctor_def link,Source.iteratorCtor,Source.iteratorCtorParams,
    mode,cls,List.foldlM,first,second,third,Bind.bind,Except.bind,Pure.pure,Except.pure]

def tail (f : IteratorResult) (i : Info) (k : Code) :=
  Instr.leave :: .jump .ret :: exitCode f.dest.name (.record iteratorName) (f.destination i k)

def promoteCode (info : Info) (k : Code) : Code :=
  .promote info :: .leave :: .promote info :: .leave :: .promote info :: .leave :: .barrier :: k

def next (f : IteratorResult) (i : Info) (k : Code) : Code :=
  .register "" (.loc f.site.loc) :: promoteCode f.dest.info (f.destination i k)

def continuation (f : IteratorResult) (i : Info) (k : Code) : Code :=
  .endCall Source.iteratorCtorName .void :: .barrier :: .drop :: f.next i k

theorem launch (link : Header.Linked library p) (nz : f.bs.size ≠ 0)
    (runtime : f.before.constantFloor = none) (budget : f.limit)
    (i : Info) (order : List Nat) (args : Stack)
    (hd : gather order args = ([.num j,.ptr a],vs)) :
    launchCtor p f.dest.info Source.iteratorCtorName order (f.tail i k) args (f.arguments a) false =
      .live (.exec Source.iteratorCtorBody :: f.continuation i k) vs (f.stage a j false false) := by
  have address : (f.started a).address (.loc f.site.loc) = .ok (.ptr f.site.loc) := by
    simp only [Memory.address,started_element nz,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have body : constructorBody p f.dest.info Source.iteratorCtorName Source.iteratorRecord
      (.loc f.site.loc) [.num j,.ptr a] vs (f.next i k) (f.started a) =
      .ok (.live (.exec Source.iteratorCtorBody :: f.continuation i k) vs
        (f.stage a j false false)) := by
    change ((f.started a).address (.loc f.site.loc)).bind (fun ptr =>
      enterFunction p Source.iteratorCtorName [ptr,.num j,.ptr a] (.drop :: f.next i k)
        vs (f.started a)) = _
    rw [address]
    exact ctor_enter link nz runtime budget
  change constructObject p f.dest.info Source.iteratorCtorName order (f.tail i k)
    args (f.arguments a) false = _
  unfold constructObject
  rw [f.dest.type]
  simp only [Source.iterator_def link,hd]
  change checked f.dest.info (returnObject p f.dest.info Source.iteratorCtorName
    Source.iteratorRecord [.num j,.ptr a] vs (f.tail i k) (f.arguments a) false) = _
  unfold returnObject
  rw [f.dest.type]
  change checked f.dest.info ((returnStorage (f.arguments a) (.barrier :: f.destination i k)).bind
    (fun (m,place) => (m.beginRecord Source.iteratorRecord.fields (some (.record iteratorName))
      p.records none none false place).bind (fun (m,obj) =>
      constructorBody p f.dest.info Source.iteratorCtorName Source.iteratorRecord obj
        [.num j,.ptr a] vs (.register "" obj :: promoteCode f.dest.info (f.destination i k)) m))) = _
  rw [f.claim]
  simp only [Except.bind,reserve link nz budget]
  exact congrArg (checked f.dest.info) body

end Theseus.Library.Ring.IteratorResult
