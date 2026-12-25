import Theseus.Logic.Certified

/-! Implicit destruction of a complete automatic record with any finite
list of disjoint, non-reference scalar members. Addresses need not be
contiguous. Ending a member retains its storage until the final release. -/
namespace Theseus.Framework.ScalarRecord
open Logic

structure Leaf where
  id : String
  (atBlock offset : Nat)
  ty : Ty
  val : Value
  scalar : ∀ name, ty ≠ .record name

structure Object where
  root : Nat
  (id cls : String)
  bytes : Nat
  fields : List Leaf

private def Leaf.addr (u : Leaf) : Addr := ⟨u.atBlock,0⟩
private def Leaf.field (u : Leaf) : Member := ⟨u.id,false,u.addr,u.offset⟩
def Leaf.image (root : Nat) (u : Leaf) : Block :=
  { storage := .member, size := 1, ty := some u.ty, fill := .uninit
    position := some (root,u.offset)
    cells := (∅ : Std.TreeMap Nat Value).insert 0 u.val }
private def Leaf.ended (root : Nat) (u : Leaf) : Block := { u.image root with phase := .ended }
private def Leaf.action (u : Leaf) : Instr := .destroy "" (.loc u.addr)
def Object.loc (o : Object) : Addr := ⟨o.root,0⟩
def Object.owns (o : Object) (j : Nat) := j = o.root ∨ j ∈ o.fields.map Leaf.atBlock
def Object.image (o : Object) : Block :=
  { storage := .auto, size := 1, ty := some (.record o.cls), fill := .uninit, cells := ∅
    localDecl := some o.id, recordBytes := o.bytes, fields := o.fields.map Leaf.field }
private def Object.ending (o : Object) := { o.image with phase := Phase.destroying }

structure Ready (m : Memory) (o : Object) : Prop where
  nz : o.root ≠ 0
  separate : (o.root :: o.fields.map Leaf.atBlock).Nodup
  start : m.blocks[o.root]? = some (some o.image)
  active : ∀ u ∈ o.fields, u.atBlock ≠ 0 ∧
    m.blocks[u.atBlock]? = some (some (u.image o.root))

structure Released (m out : Memory) (o : Object) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  retired : ∀ j, o.owns j → out.blocks[j]? = some none
  same : ∀ j, ¬o.owns j → out.blocks[j]? = m.blocks[j]?

variable {p : Program} {k : Code} {vs : Stack} {m cur : Memory} {o : Object} {root : Nat}

private def write (m : Memory) (j : Nat) (b : Block) : Memory :=
  { m with blocks := m.blocks.setIfInBounds j (some b) }

private theorem begin (h : Ready m o) :
    let cur := write m o.root o.ending
    To p (.live (.destroy "" (.loc o.loc) :: k) vs m)
      (.live (.destroyMembers (.loc o.loc) :: k) vs cur) ∧
    cur.blocks[o.root]? = some (some o.ending) ∧
    ∀ j, j ≠ o.root → cur.blocks[j]? = m.blocks[j]? := by
  intro cur
  have atRoot : m.storageAt o.loc = .ok o.image := by
    simp [Memory.storageAt,Object.loc,h.nz,h.start]
  have ok : m.implicitDestruction (.loc o.loc) = .ok cur := by
    simp only [Memory.implicitDestruction,Memory.beginDestruction,atRoot,Bind.bind,Except.bind]
    rfl
  have valid : missingReplacement m (.loc o.loc) = none := by
    simp [missingReplacement,Object.loc,h.start,Object.image]
  have lt := (Array.getElem?_eq_some_iff.mp h.start).choose
  have now : cur.blocks[o.root]? = some (some o.ending) := by simp [cur,write,lt]
  refine ⟨Segment.one ?_ ?_,now,fun j ne => Array.getElem?_setIfInBounds_ne (Ne.symm ne)⟩
  · change [autoDestroy p "" (.loc o.loc) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,Object.loc,h.start,now]

private theorem one (u : Leaf) (nz : u.atBlock ≠ 0)
    (pres : m.blocks[u.atBlock]? = some (some (u.image root))) :
    let cur := write m u.atBlock (u.ended root)
    To p (.live (u.action :: k) vs m) (.live k vs cur) ∧
      cur.blocks[u.atBlock]? = some (some (u.ended root)) := by
  intro cur
  have valid : missingReplacement m (.loc u.addr) = none := by
    simp [missingReplacement,Leaf.addr,pres,Leaf.image]
  have ok : m.implicitDestruction (.loc u.addr) = .ok m := by
    simp only [Memory.implicitDestruction,Memory.storageAt,Leaf.addr,pres,nz,↓reduceIte,
      Bind.bind,Except.bind,Leaf.image]
    have scalar := u.scalar
    cases eq : u.ty <;> first | rfl | exact (scalar _ eq).elim
  have lt := (Array.getElem?_eq_some_iff.mp pres).choose
  refine ⟨?_,by simp [cur,write,lt]⟩
  refine To.step (u := .live (.destroyMembers (.loc u.addr) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc u.addr) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,Leaf.action,Leaf.addr,pres]
  refine To.step (u := .live (.endObject (.loc u.addr) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc u.addr) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,Leaf.addr,pres]
    rfl
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc u.addr))] = _
  simp only [Memory.finishDestruction,Leaf.addr,pres]
  rfl

private theorem actions (xs : List Leaf) (ready : ∀ u ∈ xs,
    m.blocks[u.atBlock]? = some (some (u.image root))) :
    m.fieldActions (xs.map Leaf.field) = xs.reverse.map (fun u => ("", Value.loc u.addr)) := by
  simp only [Memory.fieldActions,← List.map_reverse]
  have h : ∀ u ∈ xs.reverse, m.blocks[u.atBlock]? = some (some (u.image root)) :=
    fun u eq => ready u (by simpa using eq)
  generalize xs.reverse = ys at h ⊢
  induction ys with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.filterMap_cons,ih (fun x hx => h x (.tail _ hx))]
    simp only [List.map_cons,Leaf.field,Leaf.addr,Bind.bind,Option.bind,Pure.pure,h u (.head _)]
    rfl

private theorem series (xs : List Leaf) (nd : (xs.map Leaf.atBlock).Nodup)
    (ready : ∀ u ∈ xs, u.atBlock ≠ 0 ∧ m.blocks[u.atBlock]? = some (some (u.image root))) :
    ∃ out, To p (.live (xs.map Leaf.action ++ k) vs m) (.live k vs out) ∧
      out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size ∧
      (∀ u ∈ xs, out.blocks[u.atBlock]? = some (some (u.ended root))) ∧
      ∀ j, j ∉ xs.map Leaf.atBlock → out.blocks[j]? = m.blocks[j]? := by
  induction xs generalizing m with
  | nil => exact ⟨m,.refl,rfl,rfl,by simp,by simp⟩
  | cons u us ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨a,pres⟩ := one (p := p) (root := root) (k := us.map Leaf.action ++ k)
      (vs := vs) u (ready u (.head _)).1 (ready u (.head _)).2
    obtain ⟨out,b,scopes,size,done,same⟩ := ih (m := write m u.atBlock (u.ended root)) nd.2 (by
      intro v hv
      have away : u.atBlock ≠ v.atBlock :=
        fun eq => nd.1 (eq.symm ▸ List.mem_map_of_mem hv)
      exact ⟨(ready v (.tail _ hv)).1, (Array.getElem?_setIfInBounds_ne away).trans
        (ready v (.tail _ hv)).2⟩)
    refine ⟨out,a.trans b,scopes,by simp [size,write],?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (same _ nd.1).trans pres
      · exact done _ hv
    · simp only [List.map_cons,List.mem_cons,not_or]
      exact fun j ne => (same _ ne.2).trans (Array.getElem?_setIfInBounds_ne (Ne.symm ne.1))

private abbrev Store := Array (Option Block)

private def free (fuel : Nat) (xs : List Leaf) (bs : Store) : Store :=
  (xs.map Leaf.field).foldl (fun bs f =>
    match f.binding with
    | some a => if f.isRef then bs else Memory.retire fuel bs a.block
    | none => bs) bs

private theorem frame (bs : Store) (t : Nat) (xs : List Leaf) (nd : (xs.map Leaf.atBlock).Nodup)
    (done : ∀ u ∈ xs, bs[u.atBlock]? = some (some (u.ended root))) :
    let out := free (t+1) xs bs
    out.size = bs.size ∧
    (∀ j, j ∈ xs.map Leaf.atBlock → out[j]? = some none) ∧
    ∀ j, j ∉ xs.map Leaf.atBlock → out[j]? = bs[j]? := by
  induction xs generalizing bs with
  | nil => exact ⟨rfl,by simp,by simp [free]⟩
  | cons u us ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have pres := done u (.head _)
    have lt := (Array.getElem?_eq_some_iff.mp pres).choose
    have update : Memory.retire (t+1) bs u.atBlock = bs.setIfInBounds u.atBlock none := by
      rw [Memory.retire,pres]
      rfl
    obtain ⟨size,cleared,same⟩ := ih (bs.setIfInBounds u.atBlock none) nd.2 (by
      intro v hv
      have away : u.atBlock ≠ v.atBlock :=
        fun eq => nd.1 (eq.symm ▸ List.mem_map_of_mem hv)
      exact (Array.getElem?_setIfInBounds_ne away).trans (done v (.tail _ hv)))
    have first : free (t+1) (u::us) bs = free (t+1) us (bs.setIfInBounds u.atBlock none) := by
      rw [← update]
      rfl
    simp only [first,List.map_cons,List.mem_cons,not_or]
    refine ⟨by simp [size],?_,fun j ne => (same _ ne.2).trans
      (Array.getElem?_setIfInBounds_ne (Ne.symm ne.1))⟩
    intro j hj
    rcases hj with rfl | hj
    · rw [same _ nd.1]
      simp [lt]
    · exact cleared _ hj

private theorem release (nz : o.root ≠ 0) (nd : (o.root :: o.fields.map Leaf.atBlock).Nodup)
    (start : m.blocks[o.root]? = some (some o.ending))
    (done : ∀ u ∈ o.fields, m.blocks[u.atBlock]? = some (some (u.ended o.root))) :
    Released m (m.finishDestruction (.loc o.loc)) o := by
  rw [List.nodup_cons] at nd
  have lt := (Array.getElem?_eq_some_iff.mp start).choose
  obtain ⟨t,size⟩ : ∃ t, m.blocks.size = t+1+1 := ⟨m.blocks.size-2,by omega⟩
  let bs := m.blocks.setIfInBounds o.root none
  have finish : m.finishDestruction (.loc o.loc) =
      Memory.mk (free (t+1) o.fields bs) m.scopes := by
    simp only [Memory.finishDestruction,Object.loc,start]
    change Memory.mk (Memory.retire m.blocks.size m.blocks o.root) m.scopes = _
    rw [size,Memory.retire,start]
    rfl
  obtain ⟨sz,cleared,same⟩ := frame (root := o.root) bs t o.fields nd.2 (by
    intro u hu
    have away : o.root ≠ u.atBlock :=
      fun eq => nd.1 (eq.symm ▸ List.mem_map_of_mem hu)
    exact (Array.getElem?_setIfInBounds_ne away).trans (done u hu))
  rw [finish]
  refine ⟨rfl,sz.trans (by simp [bs]),?_,?_⟩
  · intro j hj
    rcases hj with rfl | hj
    · exact (same _ nd.1).trans (by simp [bs,lt])
    · exact cleared _ hj
  · intro j hj
    have h := not_or.mp hj
    exact (same _ h.2).trans (Array.getElem?_setIfInBounds_ne (Ne.symm h.1))

/-- Execute every member action in reverse declaration order and then
retire the complete object. All other storage, including pointees, is
framed by the same pointwise equality. -/
theorem destroy (p : Program) (h : Ready m o) (k : Code) (vs : Stack) :
    ∃ out, To p (.live (.destroy "" (.loc o.loc) :: k) vs m) (.live k vs out) ∧
      Released m out o := by
  let next := write m o.root o.ending
  have nd := List.nodup_cons.mp h.separate
  obtain ⟨start,header,prior⟩ := begin (p := p) (k := k) (vs := vs) h
  have active : ∀ u ∈ o.fields, u.atBlock ≠ 0 ∧ next.blocks[u.atBlock]? =
      some (some (u.image o.root)) := by
    intro u hu
    have away : u.atBlock ≠ o.root := fun eq => nd.1 (eq ▸ List.mem_map_of_mem hu)
    exact ⟨(h.active u hu).1,(prior _ away).trans (h.active u hu).2⟩
  let tail := Instr.endObject (.loc o.loc) :: k
  have code : To p (.live (.destroyMembers (.loc o.loc) :: k) vs next)
      (.live (o.fields.reverse.map Leaf.action ++ tail) vs next) := by
    refine Segment.one ?_ rfl
    change [State.live (memberCode (.loc o.loc) next ++ k) vs next] = _
    change next.blocks[o.root]? = _ at header
    have order := actions (root := o.root) (m := next) o.fields (fun u hu => (active u hu).2)
    simp only [memberCode,Memory.memberActions,Object.loc,header,Object.ending,Object.image,
      order,List.map_map,List.append_assoc]
    rfl
  obtain ⟨cur,run,scopes,sz,ended,same⟩ := series (m := next) (k := tail) (p := p) (vs := vs)
    (root := o.root) o.fields.reverse (by
      rw [List.map_reverse,List.Nodup,List.pairwise_reverse]
      exact nd.2.imp Ne.symm) (fun u hu => active u (by simpa using hu))
  have apart : o.root ∉ o.fields.reverse.map Leaf.atBlock := by simpa using nd.1
  have gone := release h.nz h.separate ((same _ apart).trans header)
    (fun u hu => ended u (by simpa using hu))
  refine ⟨cur.finishDestruction (.loc o.loc),
    start.trans (code.trans (run.trans (Segment.one rfl rfl))),
    gone.scopes.trans scopes,gone.size.trans (sz.trans (by simp [next,write])),gone.retired,?_⟩
  intro j ne
  have h := not_or.mp ne
  exact (gone.same j ne).trans ((same j (by simpa using h.2)).trans (prior _ h.1))

open Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- The client may use the exact retirement footprint to collect private
tickets and transfer separately owned resources back to the caller. -/
theorem certify {γ : GName} {P : Assertion} {Q : Ensures}
    (h : Ready m o)
    (update : ∀ out, Released m out o → heap γ m ∗ P ⊢ |==> (heap γ out ∗ Q .fall out [])) :
    Certified γ p (.live (.destroy "" (.loc o.loc) :: k) vs m) m P k vs Q := by
  obtain ⟨out,path,retired⟩ := destroy p h k vs
  exact Certified.lift (e := .fall) (out := out) path (update out retired)

end Theseus.Framework.ScalarRecord
