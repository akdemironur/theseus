import Theseus.Library.Mini.TrackedInit

/-! Entry from a new-expression. The stored value and the plan
reference are gathered in declaration order under either operand order. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

def publish (f : Build) (i : Info) (k : Code) :=
  Instr.register trackedDtorName (.loc f.x.loc) :: .heapObject i :: k

def endCopy (f : Build) (i : Info) (k : Code) :=
  Instr.endCall trackedCopyName .void :: .drop :: f.publish i k

def endDirect (f : Build) (i : Info) (k : Code) :=
  Instr.endCall trackedCtorName .void :: .barrier :: .drop :: f.publish i k

variable {p : Program} {f : Build} {k : Code} {vs : Stack} {i : Info} {e : Expr}
  {s : String} {src : Item} {b : Budget}

theorem launch {order : List Nat} {stack args : Stack} {fn : String} {code : Code} {out : Memory}
    (link : Header.Linked library p) (nz : f.x.root ≠ 0) (room : f.x.root + 3 ≤ 2^31)
    (hd : gather order stack = (args,vs))
    (body : constructorBody p (⟨trackedTy,.prvalue,s⟩ : Info) fn Source.trackedRecord (.loc f.x.loc)
      args vs (f.publish i k) f.started = .ok (.live code vs out)) :
    launchCtor p (⟨trackedTy,.prvalue,s⟩ : Info) fn order (.heapObject i :: k) stack f.m.enter false =
      .live code vs out := by
  let j := (⟨trackedTy,.prvalue,s⟩ : Info)
  change constructObject p j fn order (.heapObject i :: k) stack f.m.enter false = _
  unfold constructObject
  simp only [show j.ty = .record trackedCls from rfl,Source.tracked_def link,hd]
  change checked j ((f.m.enter.beginRecord Source.trackedRecord.fields (some trackedTy) p.records none
    none false none).bind (fun result => constructorBody p j fn Source.trackedRecord
      result.2 args vs (.register trackedDtorName result.2 :: .heapObject i :: k) result.1)) = _
  rw [start nz room]
  exact congrArg (checked j) body

theorem copy_start (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (srcAt : Members f.m f.q src) (room : f.x.root + 4 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) :
    To p (.live (.eval (.construct (⟨trackedTy,.prvalue,s⟩ : Info) trackedCopyName [e]) ::
        .heapObject i :: k) vs f.m.enter)
      (.live (.exec Source.trackedCopy.body :: f.endCopy i k) vs (f.frame (.ref "d7" src) 0)) := by
  have nz := positive plan
  have rt := plan.destroyed.runtime
  have obj := f.direct 0 nz rt
  obtain ⟨hdr,source,_⟩ := srcAt.root
  have orig := source.transport (out := f.started)
    (f.prior 0 _ (Array.getElem?_eq_some_iff.mp source.present).choose) rt
  refine To.constructOne read (launch (args := [.loc src.loc]) link nz (by omega) rfl ?_)
  change (f.started.address (.loc f.x.loc)).bind (fun ptr =>
    enterFunction p trackedCopyName [ptr,.loc src.loc] (.drop :: f.publish i k) vs f.started) = _
  rw [obj.address]
  refine Method.enterFunction_eq (arg := .record "d7" trackedCls src.loc)
    (a := f.x.loc) (cls := trackedCls) (fn := trackedCopyName) (result := .void)
    (code := Source.trackedCopy.body) (barrier := false) (setup := []) (k := .drop :: f.publish i k)
    (m := f.started) (vs := vs) (Source.trackedCopy_def link) rt ?_ ⟨_,orig.element⟩ obj.recordName
  simpa [started,Method.Arg.cost,x] using room

theorem direct_entry_at {place : Placement} {g : Build place} (next : Code) (link : Header.Linked library p) (plan : PlanAt g.m g.q b)
    (room : g.x.root + 5 ≤ 2^31) :
    enterFunction p trackedCtorName [.ptr g.x.loc,.num g.value,.loc g.q.loc]
          (.drop :: next) vs g.started =
      .ok (.live (.exec Source.trackedCtor.body :: .endCall trackedCtorName .void :: .barrier :: .drop :: next) vs (g.frame .direct 0)) := by
  have nz := positive plan
  have rt := plan.destroyed.runtime
  have obj := g.direct 0 nz rt
  have runtime : g.started.inConstant = false := by
    have ok : g.started.constantFloor = none := rt
    simp [Memory.inConstant,ok]
  let one := Method.frame trackedCls g.x.loc .none g.started
  let two := Method.frame trackedCls g.x.loc (.val "d3" g.value) g.started
  have first : bindParam g.started.enter ⟨"this",.ptr trackedTy,false⟩ (.ptr g.x.loc) =
      .ok one := by
    have limit : ¬ g.started.blocks.size ≥ 2^31 := by simp [started]; change g.m.blocks.size+5 ≤ 2^31 at room; omega
    simp [bindParam,Memory.bind,Memory.reserve,Memory.enter,limit,-size,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    rfl
  have second : bindParam one ⟨"d3",.int,false⟩ (.num g.value) = .ok two := by
    have count : one.blocks.size = g.started.blocks.size+1 := Method.frame_size
    have limit : ¬ one.blocks.size ≥ 2^31 := by rw [count]; simp [started]; change g.m.blocks.size+5 ≤ 2^31 at room; omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [count]
    rfl
  have old := plan.layout.direct.transport (out := g.started)
    (g.prior 0 _ (Array.getElem?_eq_some_iff.mp plan.layout.direct.present).choose) rt
  have dest : two.element g.q.loc = .ok (g.q.header .live) :=
    (old.transport (out := two) (Method.prior (cls := trackedCls) (a := g.x.loc)
      (arg := .val "d3" g.value) (Array.getElem?_eq_some_iff.mp old.present).choose) rt).element
  have third : bindParam two ⟨"d4",planTy,true⟩ (.loc g.q.loc) = .ok (g.frame .direct 0) := by
    simp [bindParam,Memory.bind,dest,Bind.bind,Except.bind]
    rfl
  have className : g.started.recordName (.ptr g.x.loc) = .ok trackedCls := obj.recordName
  simp [enterFunction,Source.trackedCtor_def link,Source.trackedCtor,Source.receiver,runtime,className,
    List.foldlM,first,second,third,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem direct_entry (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (room : f.x.root + 5 ≤ 2^31) :
    enterFunction p trackedCtorName [.ptr f.x.loc,.num f.value,.loc f.q.loc]
          (.drop :: f.publish i k) vs f.started =
      .ok (.live (.exec Source.trackedCtor.body :: f.endDirect i k) vs (f.frame .direct 0)) :=
  direct_entry_at _ link plan room

theorem direct_start {arg : Expr} (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (room : f.x.root + 5 ≤ 2^31)
    (read : Eval p e f.m.enter (.num f.value) f.m.enter)
    (ref : Eval p arg f.m.enter (.loc f.q.loc) f.m.enter) :
    To p (.live (.eval (.construct (⟨trackedTy,.prvalue,s⟩ : Info) trackedCtorName [e,arg]) ::
        .heapObject i :: k) vs f.m.enter)
      (.live (.exec Source.trackedCtor.body :: f.endDirect i k) vs (f.frame .direct 0)) := by
  have nz := positive plan
  have obj := f.direct 0 nz plan.destroyed.runtime
  refine Initializer.two read ref ?_
  intro order args hd
  refine launch link nz (by omega) hd ?_
  change (f.started.address (.loc f.x.loc)).bind (fun ptr =>
    enterFunction p trackedCtorName [ptr,.num f.value,.loc f.q.loc] (.drop :: f.publish i k) vs f.started) = _
  rw [obj.address]
  exact direct_entry link plan room

end Theseus.Library.Mini.Tracked.Build
