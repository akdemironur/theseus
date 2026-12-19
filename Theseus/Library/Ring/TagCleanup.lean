import Theseus.Library.Ring.Tag

/-! Release the temporary integral_constant first, then its source
temporary including the base. Their storage remains distinct from
the two already retired parameters of the inner call. -/
namespace Theseus.Library.Ring.Tag
open Logic IndexFrame

variable {m out : Memory} {p : Program} {k : Code} {vs : Stack} {a : Addr} {c : Block}

def cleanup (m : Memory) (r b : Phase) (adopted : Bool) (arg : Option Block) : Memory :=
  ⟨(((pair m r b adopted).push arg).push none).push none,(ready m).scopes⟩

def cleared (m : Memory) : Memory :=
  ⟨Object.holes m.blocks 5,(ready m).scopes⟩

variable {r b : Phase} {adopted : Bool} {arg : Option Block}

@[simp] theorem rootAt :
    (cleanup m r b adopted arg).blocks[m.blocks.size]? = some (some (header m r)) := by
  simp only [cleanup,pair,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

@[simp] theorem baseAt :
    (cleanup m r b adopted arg).blocks[m.blocks.size+1]? = some (some (child m b adopted)) := by
  simp only [cleanup,pair,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

@[simp] theorem copyAt :
    (cleanup m r b adopted arg).blocks[m.blocks.size+2]? = some arg := by
  simp only [cleanup,pair,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem actions :
    (cleanup m .live .live true (some (param .live))).actions =
      [("",.loc (copy m)),("",.loc (root m))] := by
  rw [Memory.actions]
  simp only [show (cleanup m .live .live true (some (param .live))).scopes =
    (ready m).scopes by rfl,ready,show (copy m).block = m.blocks.size+2 by rfl,
    show (root m).block = m.blocks.size by rfl,List.filter_cons,copyAt,rootAt]
  simp [Memory.interleaveExits,locEq,root,copy,param,header,show (Phase.live != Phase.ended) = true by rfl]

theorem destroy {name : String}
    (present : m.blocks[a.block]? = some (some c)) (nz : a.block ≠ 0) (start : a.index = 0)
    (obj : c.ty = some (.record name)) (active : c.phase = .live) (fresh : c.owedAt = none)
    (only : c.elements = none)
    (write : {m with blocks := m.blocks.setIfInBounds a.block (some {c with phase := .destroying})} = out) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live (.destroyMembers (.loc a) :: k) vs out) := by
  refine Segment.one ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    rw [← write]
    simp [autoDestroy,missingReplacement,present,fresh,destroyObject,Memory.implicitDestruction,
      Memory.storageAt,nz,obj,active,only,Memory.beginDestruction,start,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  · simp only [RollbackTrace.observe,present]
    cases h : out.blocks[a.block]? with
    | none => rfl
    | some b => cases b <;> rfl

theorem members (subs : m.memberActions (.loc a) = []) :
    To p (.live (.destroyMembers (.loc a) :: k) vs m)
      (.live (.endObject (.loc a) :: k) vs m) := by
  refine Segment.one ?_ rfl
  change [State.live (memberCode (.loc a) m ++ k) vs m] = _
  simp [memberCode,subs]

theorem finish (gone : m.finishDestruction (.loc a) = out) :
    To p (.live (.endObject (.loc a) :: k) vs m) (.live k vs out) := by
  rw [← gone]
  exact Segment.one rfl rfl

private theorem setCopy :
    let live := cleanup m .live .live true (some (param .live))
    {live with blocks :=
      live.blocks.setIfInBounds (copy m).block (some {(param .live) with phase := .destroying})} =
      cleanup m .live .live true (some (param .destroying)) := by
  simp [cleanup,pair,copy,Array.setIfInBounds,Array.set_push,
    show m.blocks.size+2 < m.blocks.size+1+1+1+1+1 by omega]
  rfl

private theorem setRoot :
    let live := cleanup m .live .live true none
    {live with blocks :=
      live.blocks.setIfInBounds (root m).block (some {(header m .live) with phase := .destroying})} =
      cleanup m .destroying .live true none := by
  simp (disch := omega) [cleanup,pair,root,Array.setIfInBounds,Array.set_push,
    show m.blocks.size < m.blocks.size+1+1+1+1+1 by omega]
  repeat' first | rfl | omega | split

private theorem setBase (phase : Phase) (tag : Bool) :
    let old := cleanup m .destroying phase true none
    {old with blocks :=
      old.blocks.setIfInBounds (base m).block (some (child m b tag))} = cleanup m .destroying b tag none := by
  simp [cleanup,pair,base,Array.setIfInBounds,Array.set_push,
    show m.blocks.size+1 < m.blocks.size+1+1+1+1+1 by omega]

private theorem finish_copy :
    (cleanup m .live .live true (some (param .destroying))).finishDestruction (.loc (copy m)) =
      cleanup m .live .live true none := by
  simp only [Memory.finishDestruction,show (copy m).block = m.blocks.size+2 by rfl,
    copyAt,param]
  simp [Memory.endRecord,Memory.expire,cleanup,pair,copy,Memory.retire,
    Array.setIfInBounds,Array.set_push,Array.getElem_push,
    show m.blocks.size+2 < m.blocks.size+1+1+1+1+1 by omega]

theorem destroy_copy :
    To p (.live (.destroy "" (.loc (copy m)) :: k) vs
      (cleanup m .live .live true (some (param .live))))
      (.live k vs (cleanup m .live .live true none)) := by
  refine (destroy (a := copy m) copyAt (by simp [copy]) rfl rfl rfl rfl rfl setCopy).trans ?_
  refine (members ?_).trans (finish finish_copy)
  simp only [Memory.memberActions,show (copy m).block = m.blocks.size+2 by rfl,copyAt]
  rfl

theorem destroy_base :
    To p (.live (.destroy "" (.loc (base m)) :: k) vs (cleanup m .destroying .live true none))
      (.live k vs (cleanup m .destroying .ended false none)) := by
  refine (destroy (a := base m) baseAt (by simp [base]) rfl rfl rfl rfl rfl
    (setBase (b := .destroying) .live true)).trans ?_
  refine (members ?_).trans (finish ?_)
  · simp only [Memory.memberActions,show (base m).block = m.blocks.size+1 by rfl,baseAt]
    rfl
  · simp only [Memory.finishDestruction,show (base m).block = m.blocks.size+1 by rfl,baseAt]
    exact setBase .destroying false

private theorem finish_root :
    (cleanup m .destroying .ended false none).finishDestruction (.loc (root m)) = cleared m := by
  let old := cleanup m .destroying .ended false none
  change old.finishDestruction (.loc (root m)) = _
  simp only [Memory.finishDestruction,show (root m).block = m.blocks.size by rfl,
    show old.blocks[m.blocks.size]? = some (some (header m .destroying)) by exact rootAt]
  change old.expire m.blocks.size = _
  rw [Memory.expire,show old.blocks.size = m.blocks.size+1+1+1+1+1 by simp [old,cleanup,pair],
    Memory.retire,show old.blocks[m.blocks.size]? = some (some (header m .destroying)) by exact rootAt]
  let bs := old.blocks.setIfInBounds m.blocks.size none
  change Memory.mk (Memory.retire (m.blocks.size+1+1+1+1) bs (m.blocks.size+1)) _ = _
  have sub : bs[m.blocks.size+1]? = some (some (child m .ended false)) := by
    simp [bs,old]
  rw [Memory.retire,sub]
  change Memory.mk (bs.setIfInBounds (m.blocks.size+1) none) old.scopes = _
  simp [cleared,bs,old,cleanup,pair,Object.holes,Array.setIfInBounds,Array.set_push,
    show m.blocks.size < m.blocks.size+1+1 by omega,
    show m.blocks.size < m.blocks.size+1+1+1 by omega,
    show m.blocks.size < m.blocks.size+1+1+1+1 by omega,
    show m.blocks.size < m.blocks.size+1+1+1+1+1 by omega]

theorem destroy_root (nz : m.blocks.size ≠ 0) :
    To p (.live (.destroy "" (.loc (root m)) :: k) vs (cleanup m .live .live true none))
      (.live k vs (cleared m)) := by
  refine (destroy (a := root m) rootAt nz rfl rfl rfl rfl rfl setRoot).trans ?_
  refine To.step (u := .live (.destroy "" (.loc (base m)) :: .endObject (.loc (root m)) :: k)
    vs (cleanup m .destroying .live true none)) ?_ rfl ?_
  · change [State.live (memberCode (.loc (root m)) _ ++ k) vs _] = _
    simp only [memberCode,Memory.memberActions,show (root m).block = m.blocks.size by rfl,
      rootAt,Memory.fieldActions,header,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.filterMap_cons,guard,Bind.bind,Pure.pure,Option.bind,
      show (base m).block = m.blocks.size+1 by rfl,baseAt]
    rfl
  exact destroy_base.trans (finish finish_root)

theorem pop :
    (cleared m).leave = Method.padded m 5 := by
  simp [Memory.leave,cleared,ready,Object.holes,Method.padded,List.foldl,Memory.expire,
    Memory.retire,Array.getElem?_push,Array.getElem_push]

theorem leave (nz : m.blocks.size ≠ 0) :
    To p (.live (.leave :: k) vs (Method.padded (ready m) 2))
      (.live k vs (Method.padded m 5)) := by
  let src := cleanup m .live .live true (some (param .live))
  refine To.step (u := .live (.destroy "" (.loc (copy m)) :: .destroy "" (.loc (root m)) ::
    .expire :: k) vs src) ?_ rfl ?_
  · change [State.live (cleanupCode src ++ k) vs src] = _
    simp only [src,cleanupCode,actions]
    rfl
  refine destroy_copy.trans ((destroy_root nz).trans ?_)
  rw [← pop]
  exact Segment.one rfl rfl

end Theseus.Library.Ring.Tag
