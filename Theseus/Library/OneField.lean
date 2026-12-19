import Theseus.Library.Method

/-! Shared destructor entry and member cleanup for an automatic class
with a single scalar field. The user body runs between the two rules
and can change the field, the pointee and unrelated resources. -/

namespace Theseus.Library.OneField
open Logic

structure Site where
  cls : String
  id : String
  fieldId : String
  root : Nat
  member : Nat

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩
def Site.field (s : Site) : Addr := ⟨s.member,0⟩
def Site.header (s : Site) (phase : Phase) : Block :=
  {storage := .auto, size := 1, ty := some (.record s.cls), fill := .uninit, cells := ∅
   localDecl := some s.id, phase, recordBytes := 8, fields := [⟨s.fieldId,false,some s.field,0⟩]}

def member (root offset : Nat) (t : Ty) (v : Value) : Block :=
  {storage := .member, size := 1, ty := some t, fill := .uninit
   position := some (root,offset), cells := (∅ : Std.TreeMap Nat Value).insert 0 v}

def replace (m : Memory) (j : Nat) (b : Block) : Memory :=
  {m with blocks := m.blocks.setIfInBounds j (some b)}

def ending (m : Memory) (s : Site) := replace m s.root (s.header .destroying)
def ended (b : Block) := {b with phase := Phase.ended}

def retired (m : Memory) (s : Site) (t : Ty) (v : Value) : Memory :=
  let last := replace m s.member (ended (member s.root 0 t v))
  {last with blocks := (last.blocks.setIfInBounds s.root none).setIfInBounds s.member none}

def tail (s : Site) (k : Code) := Instr.drop :: .destroyMembers (.loc s.loc) :: .barrier :: k

variable {p : Program} {m : Memory} {s : Site} {a : Addr} {k : Code} {vs : Stack}
  {t : Ty} {v : Value} {offset root : Nat} {name : String} {body : Stmt}

theorem enter (defn : p.funcs.find? (·.name == name) =
      some ⟨name,[⟨"this",.ptr (.record s.cls),false⟩],.void,body,true⟩)
    (named : name.isEmpty = false) (nz : s.root ≠ 0)
    (header : m.blocks[s.root]? = some (some (s.header .live)))
    (runtime : m.constantFloor = none) (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy name (.loc s.loc) :: k) vs m)
      (.live (.exec body :: .endCall name .void :: .barrier :: tail s k)
        vs (Method.frame s.cls s.loc .none (ending m s))) [.entered ⟨s.loc,0,name⟩] := by
  have lt := (Array.getElem?_eq_some_iff.mp header).choose
  have active : (ending m s).blocks[s.root]? = some (some (s.header .destroying)) := by
    simp [ending,replace,lt]
  have elem : (ending m s).element s.loc = .ok (s.header .destroying) := by
    simp [Memory.element,Memory.storageAt,Site.loc,nz,active,Site.header]
  have storage : m.storageAt s.loc = .ok (s.header .live) := by
    simp [Memory.storageAt,Site.loc,nz,header]
  have beginLife : m.beginDestruction (.loc s.loc) = .ok (ending m s) := by
    simp only [Memory.beginDestruction,storage,Bind.bind,Except.bind]
    rfl
  have valid : missingReplacement m (.loc s.loc) = none := by
    simp [missingReplacement,Site.loc,header,Site.header]
  have address : (ending m s).address (.loc s.loc) = .ok (.ptr s.loc) := by
    simp only [Memory.address,elem]
    rfl
  have className : (ending m s).recordName (.ptr s.loc) = .ok s.cls := by
    simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,elem,
      Bind.bind,Except.bind,Pure.pure,Except.pure,show (s.header .destroying).elements = none from rfl]
    rfl
  have noexcept : p.funcs.any (fun f => f.name == name && f.nonThrowing) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some defn,by simp⟩
  have size : (ending m s).blocks.size = m.blocks.size := by simp [ending,replace]
  have enter := Method.enterFunction_eq (arg := .none) (a := s.loc) (cls := s.cls)
    (fn := name) (result := .void) (code := body) (barrier := true)
    (m := ending m s) (setup := []) (k := tail s k) (vs := vs) defn
    runtime (by rw [size]; exact room) trivial className
  refine Segment.one ?_ ?_
  · change [autoDestroy p name (.loc s.loc) k vs m] = _
    simp only [autoDestroy,valid,destroyObject,named,Bool.false_eq_true,↓reduceIte,
      beginLife,noexcept,address,Bind.bind,Except.bind]
    change [(match enterFunction p name (.ptr s.loc :: Method.Arg.none.values)
      (tail s k) vs (ending m s) [] with
      | .ok u => u
      | .error f => .final (.fault f))] = _
    rw [enter]
    rfl
  · have bound : s.root < (ending m s).blocks.size := by rwa [size]
    have h : (Method.frame s.cls s.loc .none (ending m s)).blocks[s.root]? =
        some (some (s.header .destroying)) := (Method.prior (arg := .none) bound).trans active
    unfold Site.loc at h
    simp only [RollbackTrace.observe,Site.loc,header,h,named]
    rfl

theorem destroy_member (nz : a.block ≠ 0)
    (present : m.blocks[a.block]? = some (some (member root offset t v)))
    (scalar : Memory.scalarElement t = true) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live k vs (replace m a.block (ended (member root offset t v)))) := by
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,present,member]
  have ok : m.implicitDestruction (.loc a) = .ok m := by
    simp only [Memory.implicitDestruction,Memory.storageAt,present,nz,↓reduceIte,
      Bind.bind,Except.bind]
    cases t <;> first | rfl | cases scalar
  refine To.step (u := .live (.destroyMembers (.loc a) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,present]
  refine To.step (u := .live (.endObject (.loc a) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc a) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,present]; rfl
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc a))] = _
  simp only [Memory.finishDestruction,present]
  rfl

theorem teardown (before : s.root < s.member)
    (header : m.blocks[s.root]? = some (some (s.header .destroying)))
    (field : m.blocks[s.member]? = some (some (member s.root 0 t v)))
    (scalar : Memory.scalarElement t = true) :
    To p (.live (.destroyMembers (.loc s.loc) :: k) vs m)
      (.live k vs (retired m s t v)) := by
  let next := replace m s.member (ended (member s.root 0 t v))
  let rest := Instr.endObject (.loc s.loc) :: k
  have lt := (Array.getElem?_eq_some_iff.mp field).choose
  have own : m.blocks[s.field.block]? = some (some (member s.root 0 t v)) := field
  have nz : s.field.block ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt before)
  refine To.step (u := .live (.destroy "" (.loc s.field) :: rest) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc s.loc) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,Site.loc,header,Site.header,
      Memory.fieldActions,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.filterMap_cons,List.filterMap_nil,Bind.bind,Option.bind,Pure.pure,own]
    rfl
  refine (destroy_member nz own scalar).trans ?_
  have hdr : next.blocks[s.root]? = some (some (s.header .destroying)) := by
    simp [next,replace,Ne.symm (Nat.ne_of_lt before),header]
  have last : (next.blocks.setIfInBounds s.root none)[s.member]? =
      some (some (ended (member s.root 0 t v))) := by
    simp [next,replace,Nat.ne_of_lt before,lt]
  have len : next.blocks.size = m.blocks.size := by simp [next,replace]
  have depth : ∃ n, next.blocks.size = n+1+1 := ⟨next.blocks.size-2,by omega⟩
  obtain ⟨n,size⟩ := depth
  refine Segment.one ?_ rfl
  change [State.live k vs (next.finishDestruction (.loc s.loc))] = _
  simp only [Memory.finishDestruction,Site.loc,hdr]
  change [State.live k vs ⟨Memory.retire next.blocks.size next.blocks s.root,next.scopes⟩] = _
  rw [size,Memory.retire,hdr]
  change [State.live k vs
    ⟨Memory.retire (n+1) (next.blocks.setIfInBounds s.root none) s.member,next.scopes⟩] = _
  rw [Memory.retire,last]
  rfl

end Theseus.Library.OneField
