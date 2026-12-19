import DynamicHeap

noncomputable section
namespace Transfer.Dynamic.End
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.OneField

def ending (m : Memory) (s : Item) := OneField.replace m s.root (header s .destroying)
def tail (s : Item) (k : Code) :=
  Instr.drop :: .destroyMembers (.loc (loc s.root)) :: .barrier :: k
def finishRight (m : Memory) (s : Item) :=
  OneField.replace m (s.root+2) (ended (Transfer.Dynamic.member s.root 8 s.model.2))
def finishBoth (m : Memory) (s : Item) :=
  OneField.replace (finishRight m s) (s.root+1) (ended (Transfer.Dynamic.member s.root 0 s.model.1))
def retired (m : Memory) (s : Item) : Memory :=
  let last := finishBoth m s
  {last with blocks :=
    ((last.blocks.setIfInBounds s.root none).setIfInBounds (s.root+1) none).setIfInBounds (s.root+2) none}

variable {p : Program} {m : Memory} {s : Item} {k : Code} {vs : Stack}
  {name : String} {body : Stmt}

-- The destructor entry follows Library.OneField.enter with both bindings present.
theorem enter (defn : p.funcs.find? (·.name == name) =
      some ⟨name,[⟨"this",.ptr (.record shape.name),false⟩],.void,body,true⟩)
    (named : name.isEmpty = false) (nz : s.root ≠ 0)
    (hdr : m.blocks[s.root]? = some (some (header s .live)))
    (runtime : m.constantFloor = none) (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy name (.loc (loc s.root)) :: k) vs m)
      (.live (.exec body :: .endCall name .void :: .barrier :: tail s k)
        vs (Method.frame shape.name (loc s.root) .none (ending m s))) [.entered ⟨(loc s.root),0,name⟩] := by
  have lt := (Array.getElem?_eq_some_iff.mp hdr).choose
  have active : (ending m s).blocks[s.root]? = some (some (header s .destroying)) := by
    simp [ending,OneField.replace,lt]
  have elem : (ending m s).element (loc s.root) = .ok (header s .destroying) := by
    simp [Memory.element,Memory.storageAt,loc,nz,active,header]
  have storage : m.storageAt (loc s.root) = .ok (header s .live) := by
    simp [Memory.storageAt,loc,nz,hdr]
  have beginLife : m.beginDestruction (.loc (loc s.root)) = .ok (ending m s) := by
    simp only [Memory.beginDestruction,storage,Bind.bind,Except.bind]
    rfl
  have valid : missingReplacement m (.loc (loc s.root)) = none := by
    simp [missingReplacement,loc,hdr,header]
  have address : (ending m s).address (.loc (loc s.root)) = .ok (.ptr (loc s.root)) := by
    simp only [Memory.address,elem]
    rfl
  have className : (ending m s).recordName (.ptr (loc s.root)) = .ok shape.name := by
    simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,elem,
      Bind.bind,Except.bind,Pure.pure,Except.pure,show (header s .destroying).elements = none from rfl]
    rfl
  have noexcept : p.funcs.any (fun f => f.name == name && f.nonThrowing) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some defn,by simp⟩
  have size : (ending m s).blocks.size = m.blocks.size := by simp [ending,OneField.replace]
  have enter := Method.enterFunction_eq (arg := .none) (a := (loc s.root)) (cls := shape.name)
    (fn := name) (result := .void) (code := body) (barrier := true)
    (m := ending m s) (setup := []) (k := tail s k) (vs := vs) defn
    runtime (by rw [size]; exact room) trivial className
  refine Segment.one ?_ ?_
  · change [autoDestroy p name (.loc (loc s.root)) k vs m] = _
    simp only [autoDestroy,valid,destroyObject,named,Bool.false_eq_true,↓reduceIte,
      beginLife,noexcept,address,Bind.bind,Except.bind]
    change [(match enterFunction p name (.ptr (loc s.root) :: Method.Arg.none.values)
      (tail s k) vs (ending m s) [] with
      | .ok u => u
      | .error f => .final (.fault f))] = _
    rw [enter]
    rfl
  · have bound : s.root < (ending m s).blocks.size := by rwa [size]
    have h : (Method.frame shape.name (loc s.root) .none (ending m s)).blocks[s.root]? =
        some (some (header s .destroying)) := (Method.prior (arg := .none) bound).trans active
    unfold loc at h
    simp only [RollbackTrace.observe,loc,hdr,h,named]
    rfl

theorem expireRecord {bs : Object.StorageMap} {n : Nat}
    (root : bs[s.root]? = some (some (header s .destroying)))
    (l : (bs.setIfInBounds s.root none)[s.root+1]? =
      some (some (ended (Transfer.Dynamic.member s.root 0 s.model.1))))
    (r : ((bs.setIfInBounds s.root none).setIfInBounds (s.root+1) none)[s.root+2]? =
      some (some (ended (Transfer.Dynamic.member s.root 8 s.model.2)))) :
    Memory.retire (n+1+1) bs s.root =
      ((bs.setIfInBounds s.root none).setIfInBounds (s.root+1) none).setIfInBounds (s.root+2) none := by
  rw [Memory.retire,root]
  change Memory.retire (n+1) (Memory.retire (n+1) (bs.setIfInBounds s.root none) (s.root+1))
      (s.root+2) = _
  have retireLeft : Memory.retire (n+1) (bs.setIfInBounds s.root none) (s.root+1) =
      (bs.setIfInBounds s.root none).setIfInBounds (s.root+1) none := by
    rw [Memory.retire,l]
    rfl
  rw [retireLeft,Memory.retire,r]
  rfl

theorem teardown (hdr : m.blocks[s.root]? = some (some (header s .destroying)))
    (left : m.blocks[s.root+1]? = some (some (Transfer.Dynamic.member s.root 0 s.model.1)))
    (right : m.blocks[s.root+2]? = some (some (Transfer.Dynamic.member s.root 8 s.model.2))) :
    To p (.live (.destroyMembers (.loc (loc s.root)) :: k) vs m)
      (.live k vs (retired m s)) := by
  let rest := Instr.endObject (.loc (loc s.root)) :: k
  have bound := (Array.getElem?_eq_some_iff.mp right).choose
  refine To.step (u := .live (.destroy "" (.loc (loc (s.root+2))) ::
    .destroy "" (.loc (loc (s.root+1))) :: rest) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc (loc s.root)) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,loc,hdr,header,
      Memory.fieldActions,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.filterMap_cons,List.filterMap_nil,Bind.bind,Option.bind,Pure.pure,right,left]
    rfl
  refine (destroy_member (a := loc (s.root+2)) (Nat.succ_ne_zero _) right rfl).trans ?_
  have first : (finishRight m s).blocks[s.root+1]? = some (some (Transfer.Dynamic.member s.root 0 s.model.1)) := by
    simp [finishRight, OneField.replace, left]
  refine (destroy_member (a := loc (s.root+1)) (Nat.succ_ne_zero _) first rfl).trans ?_
  let bs := (finishBoth m s).blocks
  have root : bs[s.root]? = some (some (header s .destroying)) := by
    simp [bs,finishBoth,finishRight,OneField.replace,hdr]
  have l : (bs.setIfInBounds s.root none)[s.root+1]? =
      some (some (ended (Transfer.Dynamic.member s.root 0 s.model.1))) := by
    simp [bs,finishBoth,finishRight,OneField.replace,show s.root+1 < m.blocks.size by omega]
  have r : ((bs.setIfInBounds s.root none).setIfInBounds (s.root+1) none)[s.root+2]? =
      some (some (ended (Transfer.Dynamic.member s.root 8 s.model.2))) := by
    simp [bs,finishBoth,finishRight,OneField.replace,bound]
  have len : bs.size = m.blocks.size := by simp [bs,finishBoth,finishRight,OneField.replace]
  obtain ⟨n,size⟩ : ∃ n, bs.size = n+1+1 := ⟨bs.size-2,by omega⟩
  refine Segment.one ?_ rfl
  change [State.live k vs ((finishBoth m s).finishDestruction (.loc (loc s.root)))] = _
  simp only [Memory.finishDestruction,loc,show (finishBoth m s).blocks[s.root]? = _ from root]
  change [State.live k vs ⟨Memory.retire bs.size bs s.root,m.scopes⟩] = _
  rw [size,expireRecord root l r]
  rfl
end Transfer.Dynamic.End
