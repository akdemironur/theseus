import Theseus.Library.Ring.CtorPublish

/-! End the full expression after publication of the named result.
The three scalar parameters and the temporary are now retired. -/
namespace Theseus.Library.Ring.Fresh
open Logic Logic.Indexed

variable (f : Fresh) (n : Nat)

def cleanup (arg : Option Block) : Memory :=
  ⟨f.allocated n .live arg,f.inner :: f.scheduled :: f.rest⟩

theorem actions :
    (f.cleanup n (some (temporary .live))).actions = [("",.loc (f.atSlot 1))] := by
  rw [Memory.actions]
  simp only [cleanup,inner,registered,show (f.atSlot 1).block = f.bs.size+1 by rfl,
    List.filter_cons,tempAt]
  simp [Memory.interleaveExits,Tag.locEq,atSlot,temporary,show (Phase.live != Phase.ended) = true by rfl]

theorem setTemp (src dest : Option Block) :
    (f.allocated n .live src).setIfInBounds (f.bs.size+1) dest = f.allocated n .live dest := by
  simp (disch := omega) [allocated,objects,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem start_destroy :
    let live := f.cleanup n (some (temporary .live))
    {live with
      blocks := live.blocks.setIfInBounds (f.atSlot 1).block
        (some {(temporary .live) with phase := .destroying})} =
      f.cleanup n (some (temporary .destroying)) := by
  simp only [cleanup,atSlot,setTemp]
  rfl

theorem finish_destroy :
    (f.cleanup n (some (temporary .destroying))).finishDestruction (.loc (f.atSlot 1)) =
      f.cleanup n none := by
  have size : (f.allocated n .live (some (temporary .destroying))).size = f.bs.size+10 := by
    simp [allocated,objects]
  simp only [Memory.finishDestruction,cleanup,atSlot,tempAt]
  change Memory.mk (Memory.retire (f.allocated n .live (some (temporary .destroying))).size
    (f.allocated n .live (some (temporary .destroying))) (f.bs.size+1)) _ = _
  rw [size,Memory.retire,tempAt]
  change Memory.mk ((f.allocated n .live (some (temporary .destroying))).setIfInBounds
    (f.bs.size+1) none) _ = _
  rw [setTemp]

theorem expire : (f.cleanup n none).leave = f.after n := by
  have size : (f.allocated n .live none).size = f.bs.size+10 := by simp [allocated,objects]
  simp only [Memory.leave,cleanup,inner,List.foldl_cons,List.foldl_nil,tempAt,Memory.expire,size]
  rw [Memory.retire,tempAt]
  rfl

variable {f n} {p : Program} {k : Code} {vs : Stack} {i : Info} {left right : Expr}

theorem leave :
    To p (.live (.leave :: k) vs (f.cleanup n (some (temporary .live))))
      (.live k vs (f.after n)) := by
  let src := f.cleanup n (some (temporary .live))
  refine To.step (u := .live (.destroy "" (.loc (f.atSlot 1)) :: .expire :: k) vs src) ?_ rfl ?_
  · change [State.live (cleanupCode src ++ k) vs src] = _
    simp only [src,cleanupCode,actions]
    rfl
  refine (Tag.destroy (a := f.atSlot 1) (c := temporary .live) (f.tempAt n _)
    (Nat.succ_ne_zero _) rfl rfl rfl rfl rfl (f.start_destroy n)).trans ?_
  refine (Tag.members ?_).trans ((Tag.finish (f.finish_destroy n)).trans ?_)
  · simp only [Memory.memberActions,cleanup,atSlot,tempAt]
    rfl
  rw [← expire]
  exact Segment.one rfl rfl

theorem transfer (r : Range f.before f.base n) :
    To p (.live (f.tail i k) vs (f.current n f.published f.sc))
      (.live k vs (f.after n)) := by
  let a := f.site.loc
  let bind := Instr.bindOuter i {f.binding with isRef := true} :: .leave :: k
  refine To.step (u := .live (.promote i :: bind) (.loc a :: vs)
    (f.current n f.published f.sc)) rfl rfl ?_
  refine To.step (u := .live bind (.loc a :: vs) (f.current n f.inner f.outer)) ?_ rfl ?_
  · change [promoteObject i bind (.loc f.site.loc :: vs) (f.current n f.published f.sc)] = _
    simp [promoteObject,pop,checked,promote r,a,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine To.step (u := .live (.leave :: k) vs (f.cleanup n (some (temporary .live)))) ?_ rfl leave
  change [declareOuter i {f.binding with isRef := true} (.leave :: k)
    (.loc f.site.loc :: vs) (f.current n f.inner f.outer)] = _
  let outerMem := Memory.mk (f.allocated n .live (some (temporary .live))) (f.outer :: f.rest)
  have elem : outerMem.element f.site.loc = .ok (f.header .live) := by
    simp only [Memory.element,Memory.storageAt,outerMem,show f.site.loc.block = f.bs.size by rfl,
      rootAt,nz r,↓reduceIte]
    rfl
  have bound : bindParam outerMem {f.binding with isRef := true} (.loc f.site.loc) =
      .ok {outerMem with scopes := f.scheduled :: f.rest} := by
    simp only [bindParam,Memory.bind,elem,Bind.bind,Except.bind]
    rfl
  simp only [declareOuter,pop,current,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact congrArg (fun x => [checked i (do
    let m ← x
    pure (.live (.leave :: k) vs {m with scopes := f.inner :: m.scopes}))]) bound

theorem finish (r : Range f.before f.base n) :
    To p (.live (f.continuation i (f.tail i k)) vs (f.stage n 5))
      (.live k vs (f.after n)) := by
  let next := f.next i (f.tail i k)
  refine To.step (u := .live (.leave :: .barrier :: .drop :: next)
    (.unit :: vs) (f.stage n 5)) rfl rfl ?_
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,stage,during,paramScope,empty]
  rw [retire_params]
  refine To.step (u := .live (.drop :: next) (.unit :: vs) (f.completed n)) rfl rfl ?_
  refine To.step (u := .live next vs (f.completed n)) rfl rfl ?_
  refine (To.register "" (.loc f.site.loc)).trans ?_
  rw [publish]
  refine To.step (u := .live (f.tail i k) vs (f.current n f.published f.sc)) ?_ rfl (transfer r)
  have phase : (f.current n f.published f.sc).phaseAt f.site.loc.block = some .live := by
    simp [Memory.phaseAt,current,show f.site.loc.block = f.bs.size by rfl,nz r,rootAt]
    rfl
  change [finishLocal i f.binding f.site.loc (f.tail i k) (.loc f.site.loc :: vs)
    (f.current n f.published f.sc)] = _
  simp [finishLocal,pop,checked,phase,Tag.locEq,binding,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem exec (link : Header.Linked library p) (type : i.ty = .record ringName)
    (args : f.Arguments p n left right) (r : Range f.before f.base n)
    (direct : Range.direct f.before f.base) (pos : 0 < n) (bound : n ≤ 2^32)
    (budget : f.bs.size + 10 ≤ 2^31) :
    Segment p (.live (.exec (f.stmt i left right) :: k) vs f.before)
      (.live k vs (f.after n)) f.events :=
  (begin link r budget type args k vs).trans ((init_body link r direct pos bound).follow (finish r))

end Theseus.Library.Ring.Fresh
