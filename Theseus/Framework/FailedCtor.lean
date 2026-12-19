import Theseus.Framework.FailedScope

namespace Theseus.Framework.Failure
open Logic RollbackTrace

variable {p : Program} {Q : TracePost} {pending : List Ticket} {m out : Memory}
  {k : Code} {vs : Stack} {ctor name d id : String} {i : Info} {arg : Expr}
  {f : Param} {a x parent : Addr} {b : Block}

theorem Build.localObject
    (reserve : startLocal f (.construct i ctor [arg]) k vs m =
      .live (.eval (.construct i ctor [arg]) :: .initLocal i f a :: k) vs out)
    (next : Build p (.live (.eval (.construct i ctor [arg]) :: .initLocal i f a :: k) vs out)
      pending Q) :
    Build p (.live (.exec (.decl f (.construct i ctor [arg])) :: k) vs m) pending Q :=
  next.step (Segment.one (congrArg (fun t => [t]) reserve) rfl)

theorem Build.child
    (direct : setupField f (.construct i ctor [arg]) = .evalField none f (.construct i ctor [arg]))
    (next : Build p (.live (.eval (.construct i ctor [arg]) :: .initField i none f :: k)
      vs m) pending Q) :
    Build p (.live (.exec (.fieldInit f (.construct i ctor [arg])) :: k) vs m) pending Q := by
  apply Build.step _ next
  refine To.step (u := .live (.evalField none f (.construct i ctor [arg]) :: k) vs m) ?_ rfl
    (Segment.one rfl rfl)
  exact congrArg (fun cmd => [State.live (cmd::k) vs m]) direct

theorem Build.scalar {isRef : Bool} {v obj : Value}
    (value : Eval p arg m v m)
    (simple : ∀ k vs, evalField none ⟨id,.int,isRef⟩ arg k vs m =
      .live (.eval arg :: .initField arg.info none ⟨id,.int,isRef⟩ :: k) vs m)
    (receiver : fieldOwner m none = .ok obj)
    (write : m.initField obj ⟨id,.int,isRef⟩ v = .ok out)
    (next : Build p (.live k vs out) pending Q) :
    Build p (.live (.exec (.fieldInit ⟨id,.int,isRef⟩ arg) :: k) vs m) pending Q :=
  next.step (Exec.intField value simple receiver write k vs)

theorem Build.fall (ordinary : name ≠ "main") (quiet : m.actions = [])
    (next : Build p (.live k (.unit :: vs) m.leave) pending Q) :
    Build p (.live (.endCall name .void :: k) vs m) pending Q := by
  refine next.step (To.step ?_ rfl (Arguments.leave quiet))
  change [fallthrough name .void k vs m] = _
  simp [fallthrough,ordinary]
  rfl

theorem Build.drop {v : Value} (next : Build p (.live k vs m) pending Q) :
    Build p (.live (.drop :: k) (v :: vs) m) pending Q :=
  next.step (Segment.one rfl rfl)

theorem Build.register {v : Value}
    (next : Build p (.live k (v :: vs) (m.onExit d v)) pending Q) :
    Build p (.live (.register d v :: k) vs m) pending Q :=
  next.step (To.register d v)

theorem Build.barrier (next : Build p (.live k vs m) pending Q) :
    Build p (.live (.barrier :: k) vs m) pending Q :=
  next.step (Segment.one rfl rfl)

/-- Only the successful initField step changes the outstanding word. The
observed generation belongs to the adopted live subobject, not the parent. -/
theorem Build.publish {target : Value}
    (ty : f.ty = .record name) (owned : f.isRef = false)
    (receiver : fieldOwner m none = .ok target)
    (adopt : m.initField target f (.loc a) = .ok out)
    (present : out.blocks[a.block]? = some (some b))
    (named : b.destructor = some d)
    (next : Build p (.live k vs out) (⟨a,b.generation,d⟩ :: pending) Q) :
    Build p (.live (.initField i none f :: k) (.loc a :: vs) m) pending Q := by
  refine next.adopt (Segment.one ?_ ?_)
  · change [initializeField i none f k (.loc a :: vs) m] = _
    simp [initializeField,pop,receiver,adopt,Bind.bind,Except.bind,Pure.pure,Except.pure,Theseus.checked]
  · simp [observe,owned,ty,present,named]

theorem Build.raise {e : Expr} {n : Int} {v : Value}
    (read : Source.Reads p (Source.Access m) e n) (ty : e.info.ty = .int)
    (runtime : m.inConstant = false)
    (alloc : m.newException .int (.num n) = .ok (out,v))
    (allowed : escapesCleanup ⟨.int,v⟩ (.drop :: k) = false)
    (release : Unwind p (.live (.propagate ⟨.int,v⟩ :: .drop :: k) vs out)
      pending (Q pending)) :
    Build p (.live (.exec (.eval (.raise i (some e))) :: k) vs m) pending Q :=
  Build.failed (To.step rfl rfl
    (To.raiseInt (read m (fun _ _ h => h)) ty runtime alloc allowed)) release

end Theseus.Framework.Failure
