import Theseus.Library.IntList.Construction
import Theseus.Library.IntList.Calls

/-! Execute the linked IntList constructor on its reserved destination,
initialize head to null and register the named destructor. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {f : Fresh} {p : Program} {i : Info} {vs : Stack} {k : Code}

namespace Fresh
abbrev frame (f : Fresh) (m : Memory) := Method.frame cls f.site.loc .none m

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register dtorName (.loc f.site.loc) :: .initLocal i f.binding f.site.loc :: k

theorem launch (link : Header.Linked library p) (runtime : f.before.constantFloor = none)
    (g : Guarded f.before) (type : i.ty = ty) (space : f.bs.size + 3 ≤ 2^31) :
    To p (.live (.construct i ctorName [] :: .initLocal i f.binding f.site.loc :: k) vs
        f.destination)
      (.live (.exec Source.ctor.body :: .endCall ctorName .void :: .barrier :: .drop ::
        f.next i k) vs (f.frame f.started)) := by
  have elem := root g
  have name : f.started.recordName (.ptr f.site.loc) = .ok cls := by
    simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,elem,
      Bind.bind,Except.bind,Pure.pure,Except.pure,
      show (f.site.header .constructing).elements = none from rfl]
    rfl
  have address : f.started.address (.loc f.site.loc) = .ok (.ptr f.site.loc) := by
    simp [Memory.address,elem,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have body : constructorBody p i ctorName Source.record (.loc f.site.loc) []
      vs (f.next i k) f.started =
      .ok (.live (.exec Source.ctor.body :: .endCall ctorName .void :: .barrier :: .drop ::
        f.next i k) vs (f.frame f.started)) := by
    change (f.started.address (.loc f.site.loc)).bind (fun v =>
      enterFunction p ctorName [v] (.drop :: f.next i k) vs f.started) = _
    rw [address]
    refine Method.enterFunction_eq (setup := []) (m := f.started) (cls := cls) (a := f.site.loc)
      (fn := ctorName) (arg := .none) (code := Source.ctor.body) (result := .void)
      (k := .drop :: f.next i k) (barrier := true) (Source.ctor_def link) ?_ ?_ trivial name
    · simpa [Memory.constantFloor,started,stage,named,before] using runtime
    · simpa [started,stage,Method.Arg.cost,Nat.add_assoc] using space
  refine Segment.one ?_ rfl
  change [constructObject p i ctorName [] (.initLocal i f.binding f.site.loc :: k)
    vs f.destination false] = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [Source.record_def link]
  change [checked i ((f.destination.beginRecord Source.record.fields (some ty) p.records
    none none false (some f.site.loc)).bind (fun result => constructorBody p i ctorName
      Source.record result.2 [] vs (.register dtorName result.2 ::
        .initLocal i f.binding f.site.loc :: k) result.1))] = _
  rw [beginRecord g space]
  exact congrArg (fun r => [checked i r]) body

theorem field (g : Guarded f.before) :
    Exec p (.fieldInit Source.ptr (Source.null "12:29")) (f.frame f.started)
      (f.frame f.initialized) := by
  let m := f.frame f.started
  have nz : f.bs.size ≠ 0 := g.nz
  have elem : m.element f.site.loc = .ok (f.site.header .constructing) := by
    have atRoot : m.blocks[f.bs.size]? = some (some (f.site.header .constructing)) := by
      simp only [m,Method.frame,Method.Arg.attach,started,stage,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
    simp only [Memory.element,Memory.storageAt,show f.site.loc.block = f.bs.size from rfl,
      nz,atRoot,↓reduceIte]
    rfl
  have owner : fieldOwner m none = .ok (.loc f.site.loc) := by
    let a : Addr := ⟨f.started.blocks.size,0⟩
    have self : m.blocks[a.block]? = some (some (Method.self cls f.site.loc)) := by
      simp [m,Method.frame,Method.Arg.attach,a]
    have load : m.load (.loc a) = .ok (.ptr f.site.loc) := by
      have ne : a.block ≠ 0 := by simp [a,started,stage]
      simp only [Memory.load,Memory.element,Memory.storageAt,ne,self,↓reduceIte]
      rfl
    change (m.load (.loc a)).bind m.deref = _
    simp only [load,Memory.deref,elem,Bind.bind,Except.bind]
    rfl
  have member : m.member (.loc f.site.loc) Source.ptr.id = .ok (.loc f.site.field) := by
    simp only [Memory.member,Memory.recordAt,elem,Bind.bind,Except.bind]
    rfl
  have reserved : m.element f.site.field = .ok f.placeholder := by
    have atField : m.blocks[f.bs.size+1]? = some (some f.placeholder) := by
      simp only [m,Method.frame,Method.Arg.attach,started,stage,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
    simp only [Memory.element,Memory.storageAt,show f.site.field.block = f.bs.size+1 from rfl,
      Nat.succ_ne_zero,atField,↓reduceIte]
    rfl
  have put : m.initScalar f.site.field (.ptr .null) = .ok (f.frame f.initialized) := by
    simp only [Memory.initScalar,reserved,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [ite_eq_left (show f.site.field.index = 0 ∧ f.placeholder.size = 1 ∧
      f.placeholder.phase = .reserved ∧ f.placeholder.scalarPrefix = none from ⟨rfl,rfl,rfl,rfl⟩)]
    simp (disch := omega) [m,frame,Method.frame,Method.Arg.attach,site,Site.field,started,
      initialized,stage,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  refine Initializer.scalar (eval_null _) rfl (by intros; rfl) owner ?_
  change m.initField (.loc f.site.loc) Source.ptr (.ptr .null) = _
  simp only [Memory.initField,member,put,Bind.bind,Except.bind]
  rfl

end Fresh

theorem construct (link : Header.Linked library p) (runtime : f.before.constantFloor = none)
    (g : Guarded f.before) (type : i.ty = ty) (space : f.bs.size + 3 ≤ 2^31) :
    ∃ out, To p (.live (.exec (f.stmt i) :: k) vs f.before) (.live k vs out) ∧
      Created f out ∧ Guarded out ∧ Ready out f.site [] := by
  have post := Fresh.effects runtime g
  refine ⟨_,?_,post⟩
  refine (RecordLocal.beginCtor (Fresh.reserve space)).trans ?_
  refine (RecordLocal.noArgs (by simp [ctorCode,ctorName])).trans ((Fresh.launch link runtime g type space).trans ?_)
  refine Arguments.seq.trans ((Fresh.field g _ _).trans ?_)
  refine Arguments.block.trans ((To.leave rfl).trans ?_)
  refine (finish_void (m := f.initialized) (s := f.site) (n := 0) (fn := ctorName)
    (by decide)).trans ?_
  refine To.step (u := .live (f.next i k) vs (Method.padded f.initialized 1)) rfl rfl ?_
  refine (To.register dtorName (.loc f.site.loc)).trans ?_
  rw [Fresh.publish]
  refine RecordLocal.finish (id := f.id) (cls := cls) ?_
  have ready := post.2.2
  simp [Memory.phaseAt,show f.site.loc.block = f.site.root from rfl,ready.nz,ready.header]
  rfl

end Theseus.Library.IntList
