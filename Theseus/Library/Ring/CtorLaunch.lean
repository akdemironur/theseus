import Theseus.Library.Ring.CtorReserve

/-! Launch the selected noexcept pointer-pair constructor on the named
destination. Gather restores formal order in all six evaluations. -/
namespace Theseus.Library.Ring.Fresh
open Logic Logic.Indexed
variable {p : Program} {f : Fresh} {n : Nat}

private theorem started_element (r : Range f.before f.base n) :
    f.started.element f.site.loc = .ok (f.header .constructing) := by
  have atRoot : f.started.blocks[f.site.loc.block]? = some (some (f.header .constructing)) := by
    simp (disch := omega) only [ite_eq_right,started,building,objects,site,atSlot,
      Array.getElem?_push,Array.size_push]
    simp
  simp only [Memory.element,Memory.storageAt,atRoot,show f.site.loc.block ≠ 0 from nz r,↓reduceIte]
  rfl

private theorem record_name (r : Range f.before f.base n) :
    f.started.recordName (.ptr f.site.loc) = .ok ringName := by
  simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,started_element r,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show (f.header .constructing).elements = none from rfl]
  rfl

def ctorArgs (f : Fresh) (n : Nat) : Stack :=
  [.ptr f.base,.ptr (advance f.base n),.loc (f.atSlot 1)]

theorem enter (link : Header.Linked library p) (r : Range f.before f.base n)
    (budget : f.bs.size + 10 ≤ 2^31) (k : Code) (vs : Stack) :
    enterFunction p ctorName (.ptr f.site.loc :: f.ctorArgs n) k vs f.started =
      .ok (.live (.exec Source.ctorBody :: .endCall ctorName .void :: .barrier :: k)
        vs (f.stage n 0)) := by
  have runtime : f.started.inConstant = false := by
    have ok : f.started.constantFloor = none := r.runtime
    simp [Memory.inConstant,ok]
  let one : Memory :=
    ⟨f.started.blocks.push (some f.receiver),
     {names := [("this",f.atSlot 7)],owned := [f.bs.size+7]} :: f.started.scopes⟩
  let two : Memory :=
    ⟨one.blocks.push (some f.beginArg),
     {names := [("d6",f.atSlot 8),("this",f.atSlot 7)],
      owned := [f.bs.size+8,f.bs.size+7]} :: f.started.scopes⟩
  let three : Memory :=
    ⟨two.blocks.push (some (f.endArg n)),
     {names := [("d7",f.atSlot 9),("d6",f.atSlot 8),("this",f.atSlot 7)],
      owned := [f.bs.size+9,f.bs.size+8,f.bs.size+7]} :: f.started.scopes⟩
  have first : bindParam f.started.enter ⟨"this",.ptr (.record ringName),false⟩
      (.ptr f.site.loc) = .ok one := by
    have size : f.started.enter.blocks.size = f.bs.size + 7 := by
      simp [Memory.enter,started,building,objects]
    have limit : ¬ f.started.enter.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have second : bindParam one ⟨"d6",.ptr .int,false⟩ (.ptr f.base) = .ok two := by
    have size : one.blocks.size = f.bs.size + 8 := by simp [one,started,building,objects]
    have limit : ¬ one.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam two ⟨"d7",.ptr .int,false⟩ (.ptr (advance f.base n)) = .ok three := by
    have size : two.blocks.size = f.bs.size + 9 := by simp [two,one,started,building,objects]
    have limit : ¬ two.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have fourth : bindParam three ⟨"d8",.record popperName,false⟩ (.loc (f.atSlot 1)) =
      .ok (f.stage n 0) := by
    have atTmp : three.blocks[(f.atSlot 1).block]? = some (some (temporary .live)) := by
      simp (disch := omega) only [ite_eq_right,three,two,one,started,building,objects,atSlot,
        Array.getElem?_push,Array.size_push]
      rfl
    have elem : three.element (f.atSlot 1) = .ok (temporary .live) := by
      simp only [Memory.element,Memory.storageAt,atTmp,
        show (f.atSlot 1).block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
      rfl
    simp only [bindParam,Memory.bind,elem,Bind.bind,Except.bind]
    rfl
  simp [enterFunction,Source.ctor_def link,Source.ctor,Source.ctorParams,ctorArgs,runtime,
    record_name r,List.foldlM,first,second,third,fourth,Bind.bind,Except.bind,Pure.pure,Except.pure]

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register "" (.loc f.site.loc) :: .initLocal i f.binding f.site.loc :: k

def continuation (f : Fresh) (i : Info) (k : Code) : Code :=
  .endCall ctorName .void :: .barrier :: .drop :: f.next i k

theorem launch (link : Header.Linked library p) (r : Range f.before f.base n)
    (budget : f.bs.size + 10 ≤ 2^31) {i : Info} (type : i.ty = .record ringName)
    (k : Code) (vs : Stack) (order : List Nat) (args : Stack)
    (hd : gather order args = (f.ctorArgs n,vs)) :
    launchCtor p i ctorName order (.initLocal i f.binding f.site.loc :: k) args f.tempReady false =
      .live (.exec Source.ctorBody :: f.continuation i k) vs (f.stage n 0) := by
  have address : f.started.address (.loc f.site.loc) = .ok (.ptr f.site.loc) := by
    simp only [Memory.address,started_element r,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have body : constructorBody p i ctorName Source.ringRecord (.loc f.site.loc) (f.ctorArgs n)
      vs (f.next i k) f.started =
      .ok (.live (.exec Source.ctorBody :: f.continuation i k) vs (f.stage n 0)) := by
    change (f.started.address (.loc f.site.loc)).bind (fun ptr =>
      enterFunction p ctorName (ptr :: f.ctorArgs n) (.drop :: f.next i k) vs f.started) = _
    rw [address]
    exact enter link r budget _ _
  change constructObject p i ctorName order (.initLocal i f.binding f.site.loc :: k)
    args f.tempReady false = _
  unfold constructObject
  rw [type]
  simp only [Source.ring_def link,hd]
  change checked i ((f.tempReady.beginRecord Source.ringRecord.fields (some (.record ringName))
    p.records none none false (some f.site.loc)).bind (fun result =>
    constructorBody p i ctorName Source.ringRecord result.2 (f.ctorArgs n) vs
      (.register "" result.2 :: .initLocal i f.binding f.site.loc :: k) result.1)) = _
  rw [start link r budget]
  exact congrArg (checked i) body

def tail (f : Fresh) (i : Info) (k : Code) : Code :=
  .push (.loc f.site.loc) :: .promote i :: .bindOuter i {f.binding with isRef := true} :: .leave :: k

theorem begin (link : Header.Linked library p) (r : Range f.before f.base n)
    (budget : f.bs.size + 10 ≤ 2^31) {i : Info} (type : i.ty = .record ringName)
    {left right : Expr} (args : f.Arguments p n left right) (k : Code) (vs : Stack) :
    To p (.live (.exec (f.stmt i left right) :: k) vs f.before)
      (.live (.exec Source.ctorBody :: f.continuation i (f.tail i k)) vs (f.stage n 0)) := by
  obtain ⟨l,h⟩ := args _ (destination_ambient r)
  obtain ⟨l',h'⟩ := args _ (ready_ambient r)
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i ctorName [left,right,defaultArg]) ::
    .initLocal i f.binding f.site.loc :: f.tail i k) vs f.destination) ?_ rfl ?_
  · change [startLocal f.binding (.cleanup i (.construct i ctorName [left,right,defaultArg]))
      k vs f.before] = _
    unfold startLocal
    rw [reserve budget]
    rfl
  refine Logic.Arguments.ctor3_last l h l' h' (fun tail => default_argument link budget tail) ?_
  intro order stack hd
  exact Segment.one (congrArg (fun s => [s]) (launch link r budget type _ _ order stack hd)) rfl

end Theseus.Library.Ring.Fresh
