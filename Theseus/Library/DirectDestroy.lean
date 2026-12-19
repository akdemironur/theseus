import Theseus.Library.Direct
import Theseus.Library.OneField

/-! Destruction of a complete record at the start of its allocation.
Ordinary delete schedules the real selected destructor. Its receiver
is active during the body, including for nonvirtual member accesses. -/
namespace Theseus.Library.Method.Direct
open Logic

variable {p : Program} {m : Memory} {a : Addr} {b : Block} {cls name : String}
  {j : Nat} {k : Code} {vs : Stack} {i : Info} {code : Stmt}

def during (m : Memory) (a : Addr) (b : Block) :=
  OneField.replace m a.block {b with phase := .destroying}

def cleanup (a : Addr) (k : Code) :=
  Instr.drop :: .destroyMembers (.loc a) :: .barrier :: k

theorem destroying (h : Direct m a b cls) :
    Direct (during m a b) a {b with phase := .destroying} cls :=
  ⟨h.nz,by simp [during,OneField.replace,(Array.getElem?_eq_some_iff.mp h.present).choose],
    h.bound,h.ty,.inr (.inl rfl),h.elems,h.derived,h.site,h.runtime⟩

theorem destroy (h : Direct m a b cls) (zero : a.index = 0) (live : b.phase = .live)
    (ok : b.owedAt = none) (named : name.isEmpty = false)
    (defn : p.funcs.find? (·.name == name) =
      some ⟨name,[⟨"this",.ptr (.record cls),false⟩],.void,code,true⟩)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy name (.loc a) :: k) vs m)
      (.live (.exec code :: .endCall name .void :: .barrier :: cleanup a k)
        vs (frame cls a .none (during m a b))) [.entered ⟨a,b.generation,name⟩] := by
  have storage : m.storageAt a = .ok b := by simp [Memory.storageAt,h.nz,h.present]
  have beginLife : m.beginDestruction (.loc a) = .ok (during m a b) := by
    simp only [Memory.beginDestruction,storage,Bind.bind,Except.bind,zero,live]
    rfl
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,h.present,ok]
  have noexcept : p.funcs.any (fun f => f.name == name && f.nonThrowing) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some defn,by simp⟩
  have size : (during m a b).blocks.size = m.blocks.size := by simp [during,OneField.replace]
  have enter := enterFunction_eq (arg := .none) (a := a) (cls := cls)
    (fn := name) (result := .void) (code := code) (barrier := true)
    (m := during m a b) (setup := []) (k := cleanup a k) (vs := vs) defn
    h.runtime (by rw [size]; exact room) trivial h.destroying.recordName
  refine Segment.one ?_ ?_
  · change [autoDestroy p name (.loc a) k vs m] = _
    simp only [autoDestroy,valid,destroyObject,named,Bool.false_eq_true,↓reduceIte,
      beginLife,noexcept,h.destroying.address,Bind.bind,Except.bind]
    change [(match enterFunction p name (.ptr a :: Arg.none.values)
      (cleanup a k) vs (during m a b) [] with
      | .ok u => u
      | .error f => .final (.fault f))] = _
    rw [enter]
    rfl
  · have seen := (h.destroying.inside (arg := .none)).present
    change (frame cls a .none (during m a b)).blocks[a.block]? = _ at seen
    simp only [RollbackTrace.observe,h.present,seen,named,live]
    rfl

theorem delete (h : Direct m ⟨j,0⟩ b cls) (live : b.phase = .live)
    (dynamic : b.storage = .dynamic false) (dtor : b.destructor = some name) :
    To p (.live (.free i false :: k) (.ptr ⟨j,0⟩ :: vs) m)
      (.live (.destroy name (.loc ⟨j,0⟩) :: k) (.unit :: vs) m) := by
  let a : Addr := ⟨j,0⟩
  have nz : j ≠ 0 := h.nz
  have ne : (a == Addr.null) = false := by
    change (j == 0 && true) = false
    simp [nz]
  have ptr : deletionPointer p m (.ptr a) = .ok (.ptr a) := by
    have sub : m.isBaseSubobject (.ptr a) = .ok false := by
      simp only [a,Memory.isBaseSubobject,h.receiver,Bind.bind,Except.bind,
        Pure.pure,Except.pure,h.derived]
      rfl
    have neq : (Value.ptr a == Value.ptr .null) = false := ne
    simp only [deletionPointer,sub,neq,Bool.false_eq_true,↓reduceIte]
    rfl
  let target : Checked (Option (Addr × Block)) := do
    if a == .null then return none
    let block ← m.storageAt a
    if block.phase == .destroying then throw (.ub "destructor already running")
    if block.phase != .live || block.storage != .dynamic false then
      throw (.ub "mismatched or invalid delete")
    return some (a,block)
  have storage : m.storageAt a = .ok b := by simp [a,Memory.storageAt,nz,h.present]
  have hit : target = .ok (some (a,b)) := by
    simp only [target,ne,storage,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Bool.false_eq_true,↓reduceIte,live,dynamic]
    rfl
  have found : m.deleting (.ptr a) = .ok (some (name,.loc a)) := by
    change (do
      let some (d,c) ← target | return none
      return c.destructor.map (fun name => (name,Value.loc d)) :
        Checked (Option (String × Value))) = _
    rw [hit]
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,dtor]
  refine Segment.one ?_ rfl
  change [deallocate p i false k (.ptr a :: vs) m] = _
  simp [deallocate,pop,ptr,found,checked,Bind.bind,Except.bind,Pure.pure,Except.pure,a]

end Theseus.Library.Method.Direct
