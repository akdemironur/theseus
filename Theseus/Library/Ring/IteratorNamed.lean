import Theseus.Library.Ring.IteratorTemporary

/-! A named iterator declaration reserves its slot in the initializer,
receives the constructed object back, then transfers that object's
cleanup and name to the enclosing loop scope. -/
noncomputable section
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program} {s : Site} {q : Buffer Int} {b : Block} {k : Code} {vs : Stack}
  {loc obj id : String} {bs : Object.StorageMap} {sc : Scope} {rest : List Scope}
  {a : Addr} {i : Info}

def localTail (f : IteratorResult) (id : String) (i : Info) (k : Code) : Code :=
  .push (.loc f.site.loc) :: .promote i ::
    .bindOuter i {Destination.binding id with isRef := true} :: .leave :: k

def installed (f : IteratorResult) (a : Addr) (id : String) (sc : Scope) (rest : List Scope) :
    Memory := ⟨(f.after a 0).blocks,f.binding sc id :: rest⟩

theorem local_reserve (budget : bs.size + 7 ≤ 2^31) :
    let f := named bs sc rest id
    f.before.enter.reserveLocal (Destination.binding id) = .ok (f.initial,f.site.loc) := by
  intro f
  have limit : ¬ f.before.enter.blocks.size ≥ 2^31 := by change ¬ bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,Destination.binding,Memory.reserve,limit,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem install (nz : bs.size ≠ 0) :
    let f := named bs sc rest id
    To p (.live (f.destination i (f.localTail id i k)) (.loc f.site.loc :: vs) (f.after a 0))
      (.live k vs (f.installed a id sc rest)) := by
  intro f
  let address := f.site.loc
  let ty := {Destination.binding id with isRef := true}
  let bind := Instr.bindOuter i ty :: .leave :: k
  let after := f.after a 0
  let obj := Value.loc address
  let bound : Scope := {f.binding sc id with names := sc.names}
  let outer := Memory.mk after.blocks (bound :: rest)
  let moved := Memory.mk after.blocks (f.caller :: outer.scopes)
  let last := Memory.mk after.blocks (f.caller :: (f.installed a id sc rest).scopes)
  have root : after.blocks[address.block]? = some (some (f.rootBlock .live)) :=
    f.allocated_root a 0 .live none
  have atRoot : after.element address = .ok (f.rootBlock .live) := by
    simp only [Memory.element,Memory.storageAt,root,show address.block ≠ 0 from f.root_nz nz,
      ↓reduceIte]
    rfl
  have pos : after.rootPosition after.blocks.size address.block = some (f.root,0) := by
    rw [show after.blocks.size = f.bs.size + 7 from f.after_size _ _,Memory.rootPosition]
    simp only [root]
    rfl
  have ext : after.extensionTarget obj = .ok (f.root,f.scheduled,sc,rest) := by
    simp only [Memory.extensionTarget,obj,atRoot,pos,
      show after.scopes = f.scheduled :: sc :: rest by rfl,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [scheduled]
  have move : after.promote obj = .ok moved := by
    simp only [Memory.promote,ext,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [Memory.moveSelected,scheduled,Memory.selectedCleanup,site,Memory.movesWith]
    rfl
  have param : bindParam outer ty obj = .ok (f.installed a id sc rest) := by
    have elem : outer.element address = .ok (f.rootBlock .live) := atRoot
    simp only [bindParam,Memory.bind,ty,obj,elem,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live (f.localTail id i k) vs after) ?_ rfl ?_
  · have phase : after.phaseAt address.block = some .live := by
      simp [Memory.phaseAt,root,show address.block ≠ 0 from f.root_nz nz]
      rfl
    change [finishLocal i (Destination.binding id) address (f.localTail id i k)
      (.loc address :: vs) after] = _
    simp [finishLocal,pop,checked,phase,Tag.locEq,Destination.binding,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    rfl
  refine To.step (u := .live (.promote i :: bind) (obj :: vs) after) rfl rfl ?_
  refine To.step (u := .live bind (obj :: vs) moved) ?_ rfl ?_
  · change [promoteObject i bind (obj :: vs) after] = _
    simp [promoteObject,pop,checked,move,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine To.step (u := .live (.leave :: k) vs last) ?_ rfl (To.leave rfl)
  change [declareOuter i ty (.leave :: k) (obj :: vs) moved] = _
  simp only [declareOuter,pop,moved,outer,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact congrArg (fun x => [checked i (do
    let m ← x
    pure (.live (.leave :: k) vs {m with scopes := f.caller :: m.scopes}))]) param

theorem named_eval (link : Header.Linked library p) (r : Readable s (named bs sc rest id).before q b)
    (name : (named bs sc rest id).before.lookup obj = .ok (.loc s.loc)) (ne : obj ≠ id)
    (phase : Object.Ordinary k) (budget : bs.size + 7 ≤ 2^31) :
    let f := named bs sc rest id
    To p (.live (.exec (declaration id loc obj) :: k) vs f.before)
      (.live k vs (f.installed s.loc id sc rest)) := by
  intro f
  let i := prvalue loc
  let target := f.localTail id i k
  let call := Expr.call i beginName [Client.self loc obj false]
  have nz : bs.size ≠ 0 := by
    have bound := (Array.getElem?_eq_some_iff.mp r.receiver.present).choose
    change _ < bs.size at bound
    omega
  have next : f.initial.lookup obj = .ok (.loc s.loc) := by
    have eq : f.initial.lookup obj = f.before.lookup obj := by
      simp [Memory.lookup,f,named,initial,caller,List.findSome?,List.lookup,before,
        beq_eq_false_iff_ne.mpr ne]
    exact eq.trans name
  have read : Eval p (Client.self loc obj false) f.initial (.ptr s.loc) f.initial := by
    have h : Readable s f.initial q b := initial_read r
    apply Object.addressOf (Eval.var next)
    simp [Memory.address,h.receiver.element,h.direct,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval call :: f.destination i target) vs f.initial) ?_ rfl ?_
  · change [startLocal (Destination.binding id) (.cleanup i call) k vs f.before] = _
    unfold startLocal
    rw [local_reserve budget]
    rfl
  refine Arguments.call1.trans ((read _ _).trans ?_)
  exact (endpoint (i := i) (order := [0]) (stack := .ptr s.loc :: vs) (k := target)
    link r rfl (fun m v => phase m v) budget i).trans (install nz)

theorem named_spec (link : Header.Linked library p) : MakeNamed p concrete iterator lifetime := by
  intro bs sc rest id s n xs γ obj loc k vs f live name ne phase budget
  change Live s n f.before at live
  refine expose_single (xs := xs) live ?_
  intro q b c u rep ready
  have d := f.after_constructed s.loc 0
  exact acquire live rep (named_eval (loc := loc) link ready.read name ne phase budget)
    rfl ready.layout.receiver.runtime ⟨rfl,d.size,d.prior,d.other⟩

theorem iterators (link : Header.Linked library p) : Iterators p concrete iterator lifetime :=
  ⟨iteratorOps link,temporary_spec link,named_spec link,retire_spec⟩

end Theseus.Library.Ring.IteratorResult
