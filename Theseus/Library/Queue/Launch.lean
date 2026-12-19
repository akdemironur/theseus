import Theseus.Library.Queue.Construction
import Theseus.Library.Initializer

/-! Start the constructor on the reserved destination. The two argument
evaluations may be permuted. Gathering must recover parameter order. -/

namespace Theseus.Library.Queue.Fresh
open Logic Logic.Indexed
variable {p : Program} {f : Fresh} {n : Nat}

private theorem started_element (r : Range f.before f.base n) :
    f.started.element f.site.loc = .ok f.building := by
  have atRoot : f.started.blocks[f.site.root]? = some (some f.building) := by
    simp only [started,objects,site,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,Site.loc,atRoot,show f.site.root ≠ 0 from nz r,↓reduceIte]
  rfl

private theorem record_name (r : Range f.before f.base n) :
    f.started.recordName (.ptr f.site.loc) = .ok cls := by
  simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,started_element r,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.building.elements = none from rfl]
  rfl

theorem enter (link : Header.Linked library p) (r : Range f.before f.base n)
    (budget : f.bs.size + 8 ≤ 2^31) (k : Code) (vs : Stack) :
    enterFunction p ctorName [.ptr f.site.loc,.ptr f.base,.num n] k vs f.started =
      .ok (.live (.exec Source.ctor.body :: .endCall ctorName .void :: k) vs (f.stage n 0)) := by
  have runtime : f.started.inConstant = false := by
    have ok : f.started.constantFloor = none := r.runtime
    simp [Memory.inConstant,ok]
  let one : Memory :=
    ⟨f.started.blocks.push (some f.receiver),
     {names := [("this",⟨f.bs.size+5,0⟩)], owned := [f.bs.size+5]} :: f.named :: f.rest⟩
  let two : Memory :=
    ⟨one.blocks.push (some f.pointer),
     {names := [("d0",⟨f.bs.size+6,0⟩),("this",⟨f.bs.size+5,0⟩)],
      owned := [f.bs.size+6,f.bs.size+5]} :: f.named :: f.rest⟩
  have first : bindParam f.started.enter ⟨"this",.ptr ty,false⟩ (.ptr f.site.loc) =
      .ok one := by
    have size : f.started.enter.blocks.size = f.bs.size + 5 := by simp [Memory.enter,started,objects]
    have limit : ¬ f.started.enter.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have second : bindParam one ⟨"d0",.ptr .int,false⟩ (.ptr f.base) = .ok two := by
    have size : one.blocks.size = f.bs.size + 6 := by simp [one,started,objects]
    have limit : ¬ one.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam two ⟨"d1",.int,false⟩ (.num n) = .ok (f.stage n 0) := by
    have size : two.blocks.size = f.bs.size + 7 := by simp [two,one,started,objects]
    have limit : ¬ two.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  simp [enterFunction,Source.ctor_def link,Source.ctor,Source.receiver,runtime,record_name r,
    List.foldlM,first,second,third,Bind.bind,Except.bind,Pure.pure,Except.pure]

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register "" (.loc f.site.loc) :: .initLocal i f.binding f.site.loc :: k

def continuation (f : Fresh) (i : Info) (k : Code) : Code :=
  .endCall ctorName .void :: .drop :: f.next i k

theorem launch (link : Header.Linked library p) (r : Range f.before f.base n)
    (budget : f.bs.size + 8 ≤ 2^31) {i : Info} (type : i.ty = ty) (k : Code) (vs : Stack)
    (order : List Nat) (args : Stack) (hd : gather order args = ([.ptr f.base,.num n],vs)) :
    launchCtor p i ctorName order (.initLocal i f.binding f.site.loc :: k) args f.destination false =
      .live (.exec Source.ctor.body :: f.continuation i k) vs (f.stage n 0) := by
  have address : f.started.address (.loc f.site.loc) = .ok (.ptr f.site.loc) := by
    simp only [Memory.address,started_element r,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have body : constructorBody p i ctorName Source.record (.loc f.site.loc) [.ptr f.base,.num n]
      vs (f.next i k) f.started =
      .ok (.live (.exec Source.ctor.body :: f.continuation i k) vs (f.stage n 0)) := by
    change (f.started.address (.loc f.site.loc)).bind (fun ptr =>
      enterFunction p ctorName [ptr,.ptr f.base,.num n] (.drop :: f.next i k) vs f.started) = _
    rw [address]
    exact enter link r budget _ _
  change constructObject p i ctorName order (.initLocal i f.binding f.site.loc :: k)
    args f.destination false = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [Source.record_def link,hd]
  change checked i ((f.destination.beginRecord Source.record.fields (some ty) p.records none
    none false (some f.site.loc)).bind (fun result => constructorBody p i ctorName Source.record
      result.2 [.ptr f.base,.num n] vs (.register "" result.2 ::
        .initLocal i f.binding f.site.loc :: k) result.1)) = _
  rw [start r budget]
  exact congrArg (checked i) body

end Theseus.Library.Queue.Fresh
