import DynamicFields

noncomputable section
namespace Transfer.Dynamic.FreshSite
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method

variable {p : Program} {i : Info} {f : FreshSite} {k : Code} {vs : Stack}

theorem publish (nz : f.bs.size ≠ 0) :
    To p (.live (.endCall shape.ctor .void :: .barrier :: .drop ::
      .register shape.dtor (.loc f.addr) :: .initLocal i f.binding f.addr :: k)
      vs (f.call f.both)) (.live k vs f.after) := by
  let rest := Instr.register shape.dtor (.loc f.addr) :: .initLocal i f.binding f.addr :: k
  refine To.step (u := .live (.leave :: .barrier :: .drop :: rest) (.unit :: vs)
    (f.call f.both)) ?_ rfl ?_
  · change [fallthrough shape.ctor .void _ _ _] = _
    simp [fallthrough, show shape.ctor ≠ "main" by decide]
    rfl
  refine (Library.Method.leave (arg := .none)).trans ?_
  refine To.step (u := .live (.drop :: rest) (.unit :: vs) (padded f.both 1)) rfl rfl ?_
  refine To.step (u := .live rest vs (padded f.both 1)) rfl rfl ?_
  refine (To.register shape.dtor (.loc f.addr)).trans ?_
  rw [register]
  have live : f.after.phaseAt f.addr.block = some .live := by
    have present : f.after.blocks[f.bs.size]? = some (some (header f.item .live)) := by
      simp only [after, Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
    simp [Memory.phaseAt,addr,loc,nz,present]
    rfl
  have same : (Value.loc f.addr == Value.loc f.addr) = true := by
    change ((f.bs.size == f.bs.size) && true) = true
    simp
  refine Segment.one ?_ rfl
  change [finishLocal i f.binding f.addr k (.loc f.addr :: vs) f.after] = _
  simp only [finishLocal,pop,Theseus.checked,same,live,binding,Bind.bind,Except.bind]
  rfl

theorem launch (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
    (link : Header.Linked library p) (ty : i.ty = .record shape.name)
    (budget : f.bs.size + 4 ≤ 2^31) {ss : List Stmt}
    (defn : (constructor.link link).fn =
      ⟨shape.ctor,[⟨"this",.ptr (.record shape.name),false⟩],.void,.seq ss,true⟩)
    (run : ExecList p ss (f.call f.start) (f.call f.both)) :
    To p (.live (.construct i shape.ctor [] :: .initLocal i f.binding f.addr :: k) vs f.destination)
      (.live k vs f.after) := by
  let rest := Instr.register shape.dtor (.loc f.addr) :: .initLocal i f.binding f.addr :: k
  have found := (constructor.link link).found
  rw [defn] at found
  have root : Direct f.start f.addr (header f.item .constructing) shape.name := direct nz rt
  have entry := enterFunction_eq (arg := .none) (k := .drop :: rest) (setup := [])
    (vs := vs) (fn := shape.ctor) found root.runtime
    (by simp [start,active,image,Arg.cost]; omega) trivial root.recordName
  have enter : constructorBody p i shape.ctor layout.record (.loc f.addr) [] vs rest f.start =
      .ok (.live (.exec (.seq ss) :: .endCall shape.ctor .void :: .barrier :: .drop :: rest)
        vs (f.call f.start)) := by
    simp only [constructorBody,show rowSetup i (.loc f.addr) layout.record.fields f.start =
      .ok [] by rfl,root.address,Bind.bind,Except.bind]
    exact entry
  refine To.step (u := .live (.exec (.seq ss) :: .endCall shape.ctor .void ::
    .barrier :: .drop :: rest) vs (f.call f.start)) ?_ rfl ?_
  · change [constructObject p i shape.ctor [] (.initLocal i f.binding f.addr :: k)
      vs f.destination false] = _
    have selected : p.records.find? (·.name == shape.name) = some layout.record :=
      (layout.link link).found
    simp only [constructObject,ty,selected]
    change [Theseus.checked i ((f.destination.beginRecord [lhs,rhs] (some (.record shape.name)) p.records
      none none false (some f.addr)).bind (fun next => constructorBody p i shape.ctor layout.record next.2
        [] vs (.register shape.dtor next.2 :: .initLocal i f.binding f.addr :: k) next.1))] = _
    rw [beginRecord nz budget]
    exact congrArg (fun t => [Theseus.checked i t]) enter
  exact Arguments.seq.trans (run.run.trans (publish nz))

-- Empty argument lists still take the constructor-order relation.
theorem noArgs {m : Memory} :
    To p (.live (.eval (.construct i shape.ctor []) :: k) vs m)
      (.live (.construct i shape.ctor [] :: k) vs m) := by
  have ordinary : ctorCode i shape.ctor [] = [.construct i shape.ctor []] := by
    simp [ctorCode,shape]
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct =>
    simp only [List.zipIdx_nil,ordinary,List.cons_append,List.nil_append]
    exact .refl
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[]] at mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [ordinary,List.cons_append,List.nil_append]
    exact .refl

theorem construct (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
    (link : Header.Linked library p) (ty : i.ty = .record shape.name)
    (budget : f.bs.size + 4 ≤ 2^31) :
    Exec p (.seq [.decl f.binding (.construct i shape.ctor [])]) f.before f.after := by
  intro k vs
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i shape.ctor []) ::
    .initLocal i f.binding f.addr :: k) vs f.destination) ?_ rfl ?_
  · change [startLocal f.binding (.construct i shape.ctor []) k vs f.before] = _
    simp only [startLocal,reserve budget]
    rfl
  refine noArgs.trans ?_
  apply launch nz rt link ty budget rfl
  refine .cons (Initializer.scalar (MethodBody.nullValue rfl) rfl (fun _ _ => rfl)
    (owner nz rt) (setLeft nz rt)) ?_
  refine .cons (Initializer.scalar (MethodBody.nullValue rfl) rfl (fun _ _ => rfl)
    (owner nz rt) (setRight nz rt)) ?_
  refine .cons ?_ .nil
  intro _ _
  exact Arguments.block.trans (To.leave rfl)
end Transfer.Dynamic.FreshSite
