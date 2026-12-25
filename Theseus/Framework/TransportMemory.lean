import Theseus.Framework.Transport
import Theseus.Library.Dynamic.Storage

/-! Physical memory laws for the field action. Addresses, scopes, field
    order and subobject edges survive the renaming. The action does not
    change accesses to the cells or which blocks a scope must release. -/
namespace Theseus.Framework.Transport.Action
open Logic Logic.Indexed

variable (a : Action) {m : Memory} {b : Block} {addr : Addr} {v : Value}
  {g j n : Nat} {ty : Ty} {phase : Phase} {kind : Storage}

private theorem slot (h : Slot m addr b g ty phase v) :
    Slot (a.memory m) addr (a.block b) g ty phase v :=
  ⟨h.nz,present h.present,h.bound,h.ty,h.gen,h.state,h.stored,h.shape,h.runtime⟩

private theorem allocation (h : Allocation m j b kind ty n) :
    Allocation (a.memory m) j (a.block b) kind ty n :=
  ⟨h.nz,present h.present,h.storage,h.ty,h.extent⟩

private theorem put (m : Memory) (addr : Addr) (b : Block) (v : Value) :
    a.memory (Indexed.put m addr b v) =
      Indexed.put (a.memory m) addr (a.block b) v := by
  simp [memory,Indexed.put]
  rfl

theorem padded (m : Memory) (n : Nat) :
    a.memory (Library.Method.padded m n) = Library.Method.padded (a.memory m) n := by
  have holes (bs : Object.StorageMap) :
      (Object.holes bs n).map (Option.map a.block) =
        Object.holes (bs.map (Option.map a.block)) n := by
    induction n <;> simp [Object.holes, *]
  simp [memory,Library.Method.padded,holes]

theorem enter (m : Memory) : a.memory m.enter = (a.memory m).enter := rfl

private theorem released (m : Memory) (j : Nat) :
    a.memory (Library.Dynamic.released m j) = Library.Dynamic.released (a.memory m) j := by
  simp [memory,Library.Dynamic.released]

theorem lookup (m : Memory) (id : String) : (a.memory m).lookup id = m.lookup id := rfl

private theorem blockAt (m : Memory) (j : Nat) :
    (a.memory m).blocks[j]? = (m.blocks[j]?).map (Option.map a.block) :=
  Array.getElem?_map

private theorem storageAt (m : Memory) (addr : Addr) :
    (a.memory m).storageAt addr = (m.storageAt addr).map a.block := by
  simp only [Memory.storageAt,memory,Array.getElem?_map]
  split
  · rfl
  rcases m.blocks[addr.block]? with _ | (_ | _) <;> rfl

private theorem element (m : Memory) (addr : Addr) :
    (a.memory m).element addr = (m.element addr).map a.block := by
  rw [Memory.element,a.storageAt,Memory.element]
  cases m.storageAt addr with
  | error => rfl
  | ok b =>
    by_cases h : addr.index < b.size <;> simp [Except.map,block,h]

private theorem load (m : Memory) (v : Value) : (a.memory m).load v = m.load v := by
  cases v <;> try rfl
  rename_i addr
  rw [Memory.load,a.element,Memory.load]
  cases m.element addr <;> rfl

theorem write (m : Memory) (v w : Value) :
    (a.memory m).write v w = (m.write v w).map a.memory := by
  cases v <;> try rfl
  rename_i addr
  rw [Memory.write,a.element,Memory.write]
  cases m.element addr with
  | error => rfl
  | ok b =>
    have same : Memory.accessFault (a.block b) addr.index = Memory.accessFault b addr.index := rfl
    simp only [Except.map,same]
    cases Memory.accessFault b addr.index with
    | some => rfl
    | none => exact congrArg Except.ok (a.put m addr b w).symm

private theorem readField {f : Theseus.Member} {dest : Addr} {id : String}
    (h : Library.Method.Direct m addr b a.owner)
    (found : b.fields.find? (·.id == id) = some f) (bound : f.binding = some dest)
    (i : Info) (k : Code) (vs : Stack) :
    Theseus.readField i (a.field id) k (.loc addr :: vs) (a.memory m) =
      .live k (.loc dest :: vs) (a.memory m) := by
  simp only [Theseus.readField,pop,Bind.bind,Except.bind,a.member h found bound]
  rfl

/-- Recursive retirement follows field references and element addresses.
    Both stay fixed, even when the header uses different field IDs. -/
theorem retire (fuel : Nat) (bs : Object.StorageMap) (j : Nat) :
    (Memory.retire fuel bs j).map (Option.map a.block) =
      Memory.retire fuel (bs.map (Option.map a.block)) j := by
  let map := fun bs : Object.StorageMap => bs.map (Option.map a.block)
  induction fuel generalizing bs j with
  | zero => rfl
  | succ fuel ih =>
    rw [Memory.retire,Memory.retire,Array.getElem?_map]
    cases bs[j]? with
    | none => rfl
    | some item =>
      cases item with
      | none => rfl
      | some b =>
        let whole := fun (bs : Object.StorageMap) =>
          match b.whole with
          | none => bs
          | some view => bs.setIfInBounds view.block none
        let children := match b.pending with
          | none => b.elements.getD #[]
          | some x => (b.elements.getD #[]).push x
        let elem := fun (bs : Object.StorageMap) (x : Addr) => Memory.retire fuel bs x.block
        let child := fun (bs : Object.StorageMap) (f : Theseus.Member) =>
          match f.binding with
          | some x => if f.isRef then bs else Memory.retire fuel bs x.block
          | none => bs
        have remove : map (whole (bs.setIfInBounds j none)) =
            whole ((map bs).setIfInBounds j none) := by
          cases h : b.whole <;> simp [whole,h,map]
        have elems : ∀ bs, map (children.foldl elem bs) = children.foldl elem (map bs) := by
          intro bs
          exact (Array.foldl_hom map (g₁ := elem) (g₂ := elem)
            (fun _ x => (ih _ x.block).symm)).symm
        have fields : ∀ bs, map (b.fields.foldl child bs) =
            (a.block b).fields.foldl child (map bs) := by
          have step : ∀ bs f, child (map bs) f = map (child bs f) := by
            intro xs f
            unfold child
            cases f.binding with
            | none => rfl
            | some x => cases f.isRef <;> first | rfl | exact (ih _ x.block).symm
          intro xs
          rw [← List.foldl_hom map (g₁ := child) (g₂ := child) step]
          simp only [block]
          split
          · rw [List.foldl_map]
          · rfl
        change map (b.fields.foldl child (children.foldl elem (whole (bs.setIfInBounds j none)))) =
          (a.block b).fields.foldl child (children.foldl elem (whole ((map bs).setIfInBounds j none)))
        rw [fields,elems,remove]

theorem expire (m : Memory) (j : Nat) : a.memory (m.expire j) = (a.memory m).expire j := by
  simp [Memory.expire,memory,a.retire]

theorem leave (m : Memory) : a.memory m.leave = (a.memory m).leave := by
  let release := fun (m : Memory) (id : Nat) =>
    match m.blocks[id]? with
    | some (some {storage := .member, ..}) => m
    | _ => m.expire id
  have releaseEq : ∀ mem id, release (a.memory mem) id = a.memory (release mem id) := by
    intro mem id
    unfold release
    rw [a.blockAt]
    rcases mem.blocks[id]? with _ | (_ | b) <;> try exact (a.expire mem id).symm
    obtain ⟨storage, _⟩ := b
    cases storage <;> first | rfl | exact (a.expire mem id).symm
  match m with
  | ⟨bs,[]⟩ => rfl
  | ⟨bs,s :: ss⟩ => exact (List.foldl_hom a.memory (g₁ := release) (g₂ := release)
      (init := ⟨bs,ss⟩) (l := s.owned) releaseEq).symm

private theorem endRecord (m : Memory) (obj : Value) :
    a.memory (m.endRecord obj) = (a.memory m).endRecord obj := by
  cases obj <;> first | rfl | exact a.expire _ _

private theorem finishDestruction (m : Memory) (obj : Value) :
    a.memory (m.finishDestruction obj) = (a.memory m).finishDestruction obj := by
  cases obj <;> try rfl
  rename_i addr
  rw [Memory.finishDestruction,Memory.finishDestruction,a.blockAt]
  rcases m.blocks[addr.block]? with _ | (_ | b) <;> try exact a.endRecord _ (.loc addr)
  have same : (a.block b).storage = b.storage := rfl
  simp only [Option.map_some,same]
  split
  · simp [memory]
    rfl
  · exact a.endRecord _ (.loc addr)

theorem actions (m : Memory) : (a.memory m).actions = m.actions := by
  have active (j : Nat) :
      (a.memory m).blocks[j]?.join.any (fun b => b.phase != .ended || b.owedAt.isSome) =
      m.blocks[j]?.join.any (fun b => b.phase != .ended || b.owedAt.isSome) := by
    simp only [memory,Array.getElem?_map]
    rcases m.blocks[j]? with _ | (_ | _) <;> rfl
  have sc : (a.memory m).scopes = m.scopes := rfl
  simp only [Memory.actions,sc]
  cases m.scopes <;> simp only [active]

theorem memberActions (m : Memory) (obj : Value) :
    (a.memory m).memberActions obj = m.memberActions obj := by
  have elems (xs : Array Addr) :
      (a.memory m).elementActions xs = m.elementActions xs := by
    unfold Memory.elementActions
    congr 1
    funext x
    simp only [memory,Array.getElem?_map]
    rcases m.blocks[x.block]? with _ | (_ | _) <;> rfl
  have fields (b : Block) :
      (a.memory m).fieldActions (a.block b).fields = m.fieldActions b.fields := by
    have commute (xs : List Theseus.Member) :
        (a.memory m).fieldActions xs = m.fieldActions xs := by
      unfold Memory.fieldActions
      congr 1
      funext f
      simp only [memory,Array.getElem?_map]
      cases f.isRef <;> try rfl
      cases h : f.binding with
      | none => rfl
      | some x =>
        simp only [Bind.bind,Option.bind]
        rcases m.blocks[x.block]? with _ | (_ | _) <;> rfl
    rw [commute]
    simp only [block]
    split
    · simp only [Memory.fieldActions,← List.map_reverse,List.filterMap_map]
      rfl
    · rfl
  cases obj <;> try rfl
  rename_i addr
  rw [Memory.memberActions,Memory.memberActions,a.blockAt]
  rcases m.blocks[addr.block]? with _ | (_ | b) <;> try rfl
  have same : (a.block b).elements = b.elements := rfl
  simp only [Option.map_some,same,fields,elems]

private theorem beginDestruction (m : Memory) (obj : Value) :
    (a.memory m).beginDestruction obj = (m.beginDestruction obj).map a.memory := by
  cases obj <;> try rfl
  rename_i addr
  simp only [Memory.beginDestruction,Bind.bind,Except.bind,a.storageAt]
  cases m.storageAt addr with
  | error => rfl
  | ok b =>
    have same : (a.block b).phase = b.phase := rfl
    simp only [Except.map,same]
    iterate 3 (split <;> try rfl)
    simp [memory,Pure.pure,Except.pure]
    rfl

private theorem implicitDestruction (m : Memory) (obj : Value) :
    (a.memory m).implicitDestruction obj = (m.implicitDestruction obj).map a.memory := by
  cases obj <;> try rfl
  rename_i addr
  simp only [Memory.implicitDestruction,Bind.bind,Except.bind,a.storageAt,a.beginDestruction]
  cases m.storageAt addr with
  | error => rfl
  | ok b =>
    have phase : (a.block b).phase = b.phase := rfl
    have ty : (a.block b).ty = b.ty := rfl
    have elems : (a.block b).elements = b.elements := rfl
    simp only [Except.map,phase,ty,elems]
    repeat' first | rfl | split

variable {p q : Program} {k code : Code} {vs : Stack} {i : Info}
open CoreLife (outgoing)

-- All of these steps preserve the observation by reduction. The remaining
-- goal compares the outgoing transitions under the instruction renaming.
local macro "memory_edge " h:ident : tactic =>
  `(tactic| (constructor
             case events =>
               intro _ _
               simp only [state,List.map_cons,List.cons_append,$h:term,RollbackTrace.observe]
             simp only [state,List.map_cons,List.cons_append,$h:term]))

theorem endObject (p q : Program) (k code : Code) (vs : Stack) (m : Memory) (obj : Value)
    (fixed : a.instruction (.endObject obj) = .endObject obj) :
    Edge a k p q (.live (.endObject obj :: code) vs m) := by
  memory_edge fixed
  change [State.live (code.map a.instruction ++ k) vs ((a.memory m).finishDestruction obj)] =
    [State.live (code.map a.instruction ++ k) vs (a.memory (m.finishDestruction obj))]
  rw [a.finishDestruction]

theorem destroyMembers (p q : Program) (k code : Code) (vs : Stack) (m : Memory) (obj : Value)
    (fixed : a.instruction (.destroyMembers obj) = .destroyMembers obj)
    (endFixed : a.instruction (.endObject obj) = .endObject obj)
    (calls : ∀ key v, a.instruction (.destroy key v) = .destroy key v) :
    Edge a k p q (.live (.destroyMembers obj :: code) vs m) := by
  memory_edge fixed
  change [State.live (memberCode obj (a.memory m) ++ (code.map a.instruction ++ k))
    vs (a.memory m)] = [a.state k (.live (memberCode obj m ++ code) vs m)]
  simp [state,memberCode,a.memberActions,List.map_map,Function.comp_def,calls,endFixed]

theorem implicit (p q : Program) (k code : Code) (vs : Stack) (m : Memory) (obj : Value)
    (fixed : a.instruction (.destroy "" obj) = .destroy "" obj)
    (members : a.instruction (.destroyMembers obj) = .destroyMembers obj) :
    Edge a k p q (.live (.destroy "" obj :: code) vs m) := by
  have replacement : missingReplacement (a.memory m) obj = missingReplacement m obj := by
    cases obj <;> try rfl
    rename_i addr
    simp only [missingReplacement,memory,Array.getElem?_map]
    rcases m.blocks[addr.block]? with _ | (_ | _) <;> rfl
  constructor
  · simp only [state,List.map_cons,List.cons_append,fixed]
    change [autoDestroy q "" obj (code.map a.instruction ++ k) vs (a.memory m)] =
      [a.state k (autoDestroy p "" obj code vs m)]
    unfold autoDestroy
    rw [replacement]
    cases missingReplacement m obj with
    | some => rfl
    | none =>
      simp only [destroyObject,show "".isEmpty = true from rfl,↓reduceIte,a.implicitDestruction]
      cases m.implicitDestruction obj with
      | error => rfl
      | ok value => simp [state,Except.map,members]
  · intro t _step
    simp only [state,List.map_cons,List.cons_append,fixed]
    cases obj <;> try rfl
    rename_i addr
    cases t with
    | final => rfl
    | live _ _ out =>
      simp only [RollbackTrace.observe,show "".isEmpty = true from rfl,
        Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      split <;> split <;> rfl

/-- The scalar delete preconditions exclude base subobjects and destruction
    dispatch. Null and array delete are handled independently. -/
theorem deleteStep (p : Program) (i : Info) (k : Code) (vs : Stack)
    (alloc : Allocation m j b (.dynamic false) .int 1) (plain : Library.Dynamic.Plain b) :
    outgoing p (.live (.free i false :: k) (.ptr ⟨j,0⟩ :: vs) m) =
      [.live k (.unit :: vs) (Library.Dynamic.released m j)] := by
  let base : Addr := ⟨j,0⟩
  have nz : (base == Addr.null) = false := by
    change (j == 0 && true) = false
    simp [alloc.nz]
  have block : m.storageAt base = .ok b := by
    simp [Memory.storageAt,base,alloc.nz,alloc.present]
  have el : m.element base = .ok b := by simp [Memory.element,block,base,alloc.extent]
  have receiver : m.receiver (.ptr base) = .ok (base,b) := by
    simp only [Memory.receiver,Memory.deref,Memory.recordAt,el,
      plain.elements,plain.live,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have sub : m.isBaseSubobject (.ptr base) = .ok false := by
    simp [Memory.isBaseSubobject,receiver,plain.root,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ptr : deletionPointer p m (.ptr base) = .ok (.ptr base) := by
    have ne : (Value.ptr base == Value.ptr .null) = false := nz
    simp only [deletionPointer,sub,ne,Bool.false_eq_true,↓reduceIte]
    rfl
  -- This reduction is definitionally checked at each of the two uses
  -- of the machine's private deleteTarget check.
  let target : Checked (Option (Addr × Block)) := do
    if base == .null then return none
    let cell ← m.storageAt base
    if cell.phase == .destroying then throw (.ub "destructor already running")
    if cell.phase != .live || cell.storage != .dynamic false then
      throw (.ub "mismatched or invalid delete")
    return some (base,cell)
  have ok : target = .ok (some (base,b)) := by
    simp only [target,nz,block,Bind.bind,Except.bind,Bool.false_eq_true,↓reduceIte,
      plain.live,alloc.storage]
    rfl
  have noCall : m.deleting (.ptr base) = .ok none := by
    change (do
      let some (x,c) ← target | return none
      return c.destructor.map (fun fn => (fn,Value.loc x)) :
        Checked (Option (String × Value))) = _
    simp [ok,Bind.bind,Except.bind,Pure.pure,Except.pure,plain.destructor]
  have release : m.free false (.ptr base) = .ok (Library.Dynamic.released m j) := by
    change (do
      let some (x,c) ← target | return m
      if c.destructor.isSome then throw (.unsupported "record requires destructor dispatch")
      return m.expire x.block : Checked Memory) = _
    simp [ok,Bind.bind,Except.bind,Pure.pure,Except.pure,plain.destructor,base,plain.expire alloc.present]
  change [deallocate p i false k (.ptr base :: vs) m] = _
  simp [deallocate,pop,ptr,noCall,release,Theseus.checked,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem deallocate (p q : Program) (k code : Code) (vs : Stack)
    (alloc : Allocation m j b (.dynamic false) .int 1) (plain : Library.Dynamic.Plain b)
    (fixed : a.instruction (.free i false) = .free i false) :
    Edge a k p q (.live (.free i false :: code) (.ptr ⟨j,0⟩ :: vs) m) := by
  have next : Allocation (a.memory m) j b (.dynamic false) .int 1 := by
    have other : b.ty ≠ some (.record a.owner) := by rw [alloc.ty]; simp
    simpa only [outside other] using a.allocation alloc
  memory_edge fixed
  rw [deleteStep p i code vs alloc plain]
  simp only [state,List.map_cons,List.map_nil,deleteStep q i _ vs next plain,a.released]

theorem deleteNull (p q : Program) (k code : Code) (vs : Stack) (m : Memory)
    (fixed : a.instruction (.free i false) = .free i false) :
    Edge a k p q (.live (.free i false :: code) (.ptr .null :: vs) m) := by
  memory_edge fixed
  rfl

theorem leaveEdge (p q : Program) (k code : Code) (vs : Stack) (m : Memory)
    (fixed : a.instruction .leave = .leave) (finish : a.instruction .expire = .expire)
    (calls : ∀ key v, a.instruction (.destroy key v) = .destroy key v) :
    Edge a k p q (.live (.leave :: code) vs m) := by
  memory_edge fixed
  change [State.live (cleanupCode (a.memory m) ++ (code.map a.instruction ++ k))
    vs (a.memory m)] = [a.state k (.live (cleanupCode m ++ code) vs m)]
  simp [state,cleanupCode,a.actions,List.map_map,Function.comp_def,calls,finish]

theorem expireEdge (p q : Program) (k code : Code) (vs : Stack) (m : Memory)
    (fixed : a.instruction .expire = .expire) :
    Edge a k p q (.live (.expire :: code) vs m) := by
  memory_edge fixed
  change [State.live (code.map a.instruction ++ k) vs (a.memory m).leave] =
    [State.live (code.map a.instruction ++ k) vs (a.memory m.leave)]
  rw [a.leave]

theorem memberEdge {f : Theseus.Member} {dest : Addr} {id : String}
    (p q : Program) (k code : Code) (vs : Stack)
    (h : Library.Method.Direct m addr b a.owner)
    (found : b.fields.find? (·.id == id) = some f) (bound : f.binding = some dest)
    (mapped : a.instruction (.field i id) = .field i (a.field id)) :
    Edge a k p q (.live (.field i id :: code) (.loc addr :: vs) m) := by
  memory_edge mapped
  change [Theseus.readField i (a.field id) (code.map a.instruction ++ k)
    (.loc addr :: vs) (a.memory m)] =
    [a.state k (Theseus.readField i id code (.loc addr :: vs) m)]
  rw [a.readField h found bound]
  simp only [Theseus.readField,pop,Bind.bind,Except.bind,h.member found bound]
  rfl

theorem loadEdge (p q : Program) (k code : Code) (vs : Stack) (m : Memory) (v : Value)
    (fixed : a.instruction (.cast i "LValueToRValue") = .cast i "LValueToRValue") :
    Edge a k p q (.live (.cast i "LValueToRValue" :: code) (v :: vs) m) := by
  memory_edge fixed
  change [applyCast i "LValueToRValue" (code.map a.instruction ++ k) (v :: vs) (a.memory m)] =
    [a.state k (applyCast i "LValueToRValue" code (v :: vs) m)]
  simp only [applyCast,pop,castValue,Bind.bind,Except.bind,a.load,
    show ("LValueToRValue" == "MaterializeTemporaryExpr") = false from rfl,
    Bool.false_eq_true,↓reduceIte]
  cases m.load v with
  | ok => rfl
  | error e => cases e <;> rfl

theorem derefEdge (p q : Program) (k code : Code) (vs : Stack)
    (h : Library.Method.Direct m addr b a.owner)
    (fixed : a.instruction (.unary i "*" false) = .unary i "*" false) :
    Edge a k p q (.live (.unary i "*" false :: code) (.ptr addr :: vs) m) := by
  memory_edge fixed
  change [applyUnary i "*" false (code.map a.instruction ++ k) (.ptr addr :: vs)
    (a.memory m)] = [a.state k (applyUnary i "*" false code (.ptr addr :: vs) m)]
  simp only [applyUnary,pop,unaryOp,Bind.bind,Except.bind,h.designate,(a.direct h).designate]
  rfl

theorem storeEdge (p q : Program) (k code : Code) (vs : Stack) (w : Value)
    (h : Slot m addr b g ty .live v)
    (fixed : a.instruction (.binary i "=" true) = .binary i "=" true) :
    Edge a k p q (.live (.binary i "=" true :: code) (.loc addr :: w :: vs) m) := by
  have assign {m : Memory} {b : Block} (s : Slot m addr b g ty .live v) :
      binaryOp m i.ty "=" (.loc addr) w = .ok (Indexed.put m addr b w,.loc addr) := by
    simp [binaryOp,show isAssign "=" = true from rfl,s.modifiable,s.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  memory_edge fixed
  change [applyBinary i "=" true (code.map a.instruction ++ k) (.loc addr :: w :: vs)
    (a.memory m)] = [a.state k (applyBinary i "=" true code (.loc addr :: w :: vs) m)]
  simp only [applyBinary,operands,↓reduceIte,assign h,assign (a.slot h),state,a.put]

end Theseus.Framework.Transport.Action
