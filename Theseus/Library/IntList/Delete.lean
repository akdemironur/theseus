import Theseus.Library.IntList.Retire

/-! The scalar delete instruction dispatches to the node's implicit
destructor. Track its lifetime and both scalar members through release. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {n : Node} {a : Addr} {k : Code} {vs : Stack}
  {i : Info} {e : Expr}

private theorem NodeAt.target (h : NodeAt m n a) :
    m.deleting (.ptr n.loc) = .ok (some ("",.loc n.loc)) := by
  let target : Checked (Option (Addr × Block)) := do
    if n.loc == .null then return none
    let block ← m.storageAt n.loc
    if block.phase == .destroying then throw (.ub "destructor already running")
    if block.phase != .live || block.storage != .dynamic false then
      throw (.ub "mismatched or invalid delete")
    return some (n.loc,block)
  have ok : target = .ok (some (n.loc,n.header)) := by
    have nz : (n.loc == Addr.null) = false := by
      change (n.root == 0 && true) = false
      simp [h.nz]
    have present : m.storageAt n.loc = .ok n.header := by
      simp [Memory.storageAt,Node.loc,h.nz,h.header]
    simp only [target,nz,present,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Bool.false_eq_true,↓reduceIte]
    rfl
  change (do
    let some (d,c) ← target | return none
    return c.destructor.map (fun name => (name,Value.loc d)) :
      Checked (Option (String × Value))) = _
  rw [ok]
  rfl

private theorem NodeAt.pointer (h : NodeAt m n a) :
    deletionPointer p m (.ptr n.loc) = .ok (.ptr n.loc) := by
  have receiver : m.receiver (.ptr n.loc) = .ok (n.loc,n.header) := by
    simp only [Memory.receiver,Memory.deref,h.element,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    exact h.recordAt
  have sub : m.isBaseSubobject (.ptr n.loc) = .ok false := by
    simp only [Memory.isBaseSubobject,receiver,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have nz : (Value.ptr n.loc == Value.ptr .null) = false := by
    change (n.root == 0 && true) = false
    simp [h.nz]
  simp only [deletionPointer,sub,nz,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem NodeAt.begin_delete (h : NodeAt m n a) :
    To p (.live (.free i false :: k) (.ptr n.loc :: vs) m)
      (.live (.destroyMembers (.loc n.loc) :: k) (.unit :: vs) (replace m n.root n.dying)) := by
  refine To.step (u := .live (.destroy "" (.loc n.loc) :: k) (.unit :: vs) m) ?_ rfl ?_
  · change [deallocate p i false k (.ptr n.loc :: vs) m] = _
    simp [deallocate,pop,h.pointer,h.target,checked,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
  have valid : missingReplacement m (.loc n.loc) = none := by
    simp [missingReplacement,Node.loc,h.header,Node.header]
  have ok : m.implicitDestruction (.loc n.loc) = .ok (replace m n.root n.dying) := by
    simp only [Memory.implicitDestruction,Memory.storageAt,Memory.beginDestruction,Node.loc,
      h.header,h.nz,↓reduceIte,Bind.bind,Except.bind]
    rfl
  refine Segment.one ?_ ?_
  · change [autoDestroy p "" (.loc n.loc) k (.unit :: vs) m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,Node.loc,h.header]
    simp [replace,(Array.getElem?_eq_some_iff.mp h.header).choose]

theorem NodeAt.free (h : NodeAt m n a) :
    To p (.live (.free i false :: k) (.ptr n.loc :: vs) m)
      (.live k (.unit :: vs) (erase m n)) := by
  refine h.begin_delete.trans ?_
  let cur := replace m n.root n.dying
  have header : cur.blocks[n.root]? = some (some n.dying) := by
    simp [cur,replace,(Array.getElem?_eq_some_iff.mp h.header).choose]
  have data : cur.blocks[n.data.block]? = some (some (n.payload (.num n.value))) := by
    simpa [cur,replace,Node.data] using h.data.present
  have link : cur.blocks[n.next.block]? = some (some (n.link (.ptr a))) := by
    simpa [cur,replace,Node.next] using h.next.present
  refine To.step (u := .live (.destroy "" (.loc n.next) :: .destroy "" (.loc n.data) ::
    .endObject (.loc n.loc) :: k) (.unit :: vs) cur) ?_ rfl ?_
  · change [State.live (memberCode (.loc n.loc) cur ++ k) (.unit :: vs) cur] = _
    simp only [memberCode,Memory.memberActions,Node.loc,header]
    simp [Memory.fieldActions,Node.dying,Node.header,guard,List.filterMap_cons,link,data,Node.payload,Node.link,memberBlock]
    rfl
  let prev := replace cur n.next.block (ended (n.link (.ptr a)))
  have second : prev.blocks[n.data.block]? = some (some (n.payload (.num n.value))) := by
    simpa [prev,replace,Node.data,Node.next] using data
  refine (destroy_member h.next.nz link (by decide)).trans ?_
  refine (destroy_member h.data.nz second (by decide)).trans ?_
  let out := replace prev n.data.block (ended (n.payload (.num n.value)))
  have root : out.blocks[n.root]? = some (some n.dying) := by
    simpa [out,prev,replace,Node.data,Node.next] using header
  have x : out.blocks[n.data.block]? = some (some (ended (n.payload (.num n.value)))) := by
    simp [out,replace,(Array.getElem?_eq_some_iff.mp second).choose]
  have y : out.blocks[n.next.block]? = some (some (ended (n.link (.ptr a)))) := by
    have neq : n.data.block ≠ n.next.block := by simp [Node.data,Node.next]
    simp [out,prev,replace,neq,(Array.getElem?_eq_some_iff.mp link).choose]
  refine Segment.one ?_ rfl
  change [State.live k (.unit :: vs) (out.finishDestruction (.loc n.loc))] = _
  rw [release_node root x y]
  unfold out prev cur
  rw [erase.replace (by simp [Node.owns,Node.data]),
      erase.replace (by simp [Node.owns,Node.next]),erase.replace (by simp [Node.owns])]

theorem NodeAt.delete (h : NodeAt m n a) (ptr : Eval p e m (.ptr n.loc) m) :
    Eval p (.deleteObj i false e) m .unit (erase m n) := by
  intro k vs
  exact To.step rfl rfl ((ptr _ _).trans h.free)

end Theseus.Library.IntList
