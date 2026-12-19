import Theseus.Library.Ring.IteratorLaunch

/-! Publish a directly constructed result exactly once. Its single
cleanup obligation crosses the expression, body and parameter scopes.
The receiver parameter retires while the iterator survives. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed
variable (f : IteratorResult) (a : Addr) (j : Nat)

def attach (sc : Scope) : Scope :=
  {sc with owned := f.root :: sc.owned,exits := ("",.loc f.site.loc) :: sc.exits}

theorem allocated_root (phase : Phase) (r : Option Block) :
    (f.allocated a j r phase)[f.root]? = some (some (f.rootBlock phase)) := by
  have lt := f.root_lt
  simp (disch := omega) only [ite_eq_right,allocated,
    Array.getElem?_push,Array.size_push,pair_size,rootAt]

theorem publish :
    (f.completed a j).onExit "" (.loc f.site.loc) = f.current a j (f.attach {} :: f.outer) := by
  have schedule : Memory.schedule f.launchScope f.site.loc "" = f.attach {} := by
    simp [Memory.schedule,launchScope,attach,site,bne]
  simp only [Memory.onExit,completed,baseScopes,Memory.markLive,
    show f.site.loc.block = f.root by rfl,allocated_root,schedule]
  change Memory.mk ((f.allocated a j (some (Method.self ringName a)) .constructing).setIfInBounds
    f.root (some (f.rootBlock .live))) (f.attach {} :: f.outer) = _
  rcases f with ⟨bs,rest,dest⟩
  cases dest <;> simp [current,allocated,pair,root,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem receiver_ne : f.initial.blocks.size ≠ f.root := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest <;> simp [initial,root,Memory.enter,before]

theorem retire :
    (f.current a j (f.params :: f.scheduled :: f.rest)).leave = f.after a j := by
  let m := f.current a j (f.scheduled :: f.rest)
  have present : m.blocks[f.initial.blocks.size]? = some (some (Method.self ringName a)) := by
    rcases f with ⟨bs,rest,dest⟩
    cases dest <;> simp (disch := omega) only [m,current,allocated,pair,initial,before,Memory.enter,
      Array.getElem?_push,Array.size_push,ite_eq_right] <;> rfl
  change Method.release m f.initial.blocks.size = _
  rw [Method.release_param present]
  rcases f with ⟨bs,rest,dest⟩
  cases dest <;> simp [m,current,after,allocated,pair,initial,before,Memory.enter,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem scheduled_eq : f.attach f.caller = f.scheduled := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest <;> rfl

variable {f a j} {p : Program} {k : Code} {vs : Stack} {i : Info}

theorem promote (nz : f.bs.size ≠ 0) (outer : Scope) (tail : List Scope) (inner : Scope)
    (kind : inner = {} ∨ inner = f.params) :
    let before := f.current a j (f.attach inner :: outer :: tail)
    let out := f.current a j (inner :: f.attach outer :: tail)
    To p (.live (.promote i :: k) (.loc f.site.loc :: vs) before)
      (.live k (.loc f.site.loc :: vs) out) := by
  intro m out
  have elem : m.element f.site.loc = .ok (f.rootBlock .live) := by
    simp only [Memory.element,Memory.storageAt,m,current,
      show f.site.loc.block = f.root by rfl,allocated_root,
      show f.root ≠ 0 from f.root_nz nz,↓reduceIte]
    rfl
  have position : m.rootPosition m.blocks.size f.root = some (f.root,0) := by
    have size : m.blocks.size = f.start + 5 := by simp [m,current,allocated,pair_size]
    rw [size,Memory.rootPosition]
    simp only [m,current,allocated_root]
    rfl
  have move : Memory.extensionTarget m (.loc f.site.loc) =
      .ok (f.root,f.attach inner,outer,tail) := by
    have pos : m.rootPosition m.blocks.size f.site.loc.block = some (f.root,0) := position
    simp only [Memory.extensionTarget,elem,pos,
      show m.scopes = f.attach inner :: outer :: tail by rfl,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [attach]
  have transfer : m.promote (.loc f.site.loc) = .ok out := by
    simp only [Memory.promote,move,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rcases kind with rfl | rfl
    · simp [Memory.moveSelected,attach,Memory.selectedCleanup,site,Memory.movesWith]
      rfl
    · simp [Memory.moveSelected,attach,Memory.selectedCleanup,site,Memory.movesWith,
        params,Method.scope,Method.Arg.names,Method.Arg.owned,f.receiver_ne]
      rfl
  refine Segment.one ?_ rfl
  change [promoteObject i k (.loc f.site.loc :: vs) m] = _
  simp [promoteObject,pop,checked,transfer,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem return_result (nz : f.bs.size ≠ 0) :
    To p (.live (promoteCode i k) (.loc f.site.loc :: vs)
      (f.current a j (f.attach {} :: f.outer)))
      (.live k (.loc f.site.loc :: vs) (f.after a j)) := by
  refine (promote nz {} _ {} (.inl rfl)).trans ((To.leave rfl).trans ?_)
  refine (promote nz f.params _ {} (.inl rfl)).trans ((To.leave rfl).trans ?_)
  refine (promote nz f.caller f.rest f.params (.inr rfl)).trans ?_
  rw [scheduled_eq]
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,current,params,Method.scope,empty]
  rw [retire]
  exact Segment.one rfl rfl

theorem finish (nz : f.bs.size ≠ 0) (runtime : f.before.constantFloor = none) :
    To p (.live (.exec Source.iteratorCtorBody :: f.continuation i k) vs (f.stage a j false false))
      (.live (f.destination i k) (.loc f.site.loc :: vs) (f.after a j)) := by
  refine (ctor_body nz runtime _ _).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: .drop :: f.next i k)
    (.unit :: vs) (f.stage a j true true)) rfl rfl ?_
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,stage,ctorScope,empty]
  rw [release]
  refine To.step (u := .live (.drop :: f.next i k) (.unit :: vs) (f.completed a j)) rfl rfl ?_
  refine To.step (u := .live (f.next i k) vs (f.completed a j)) rfl rfl ?_
  refine (To.register "" (.loc f.site.loc)).trans ?_
  rw [publish]
  exact return_result nz

end Theseus.Library.Ring.IteratorResult
