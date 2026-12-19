import Theseus.Library.PointerLocal
import Theseus.Library.Unique.Calls

/-! Save the old pointer, set the owning field to null, then return the
saved pointer. Neither the pointee nor its lifetime changes. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed PointerLocal

variable {p : Program} {m : Memory} {s : Site} {q : Point}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}

private abbrev params (m : Memory) (s : Site) := Method.frame cls s.loc .none m

private theorem params_size :
    (params m s).blocks.size = m.blocks.size+1 := by
  simp [params,Method.frame,Method.Arg.attach]

private theorem inside (h : Ready m s q) (b : Block) :
    Inside (place (params m s) "d4" b) s q := by
  let mid := place (params m s) "d4" b
  have rt : (params m s).constantFloor = none := by
    simpa [params,Method.frame,Method.scope,Memory.constantFloor] using h.runtime
  have state : Ready mid s q := by
    refine h.transport (PointerLocal.runtime _ _ rt) ?_
    intro j lt _
    exact (PointerLocal.prior _ _ (m := params m s) (by rw [params_size]; omega)).trans
      (Method.prior (arg := .none) lt)
  refine ⟨state.layout.active,state.cell,⟨⟨m.blocks.size,0⟩,rfl,?_⟩⟩
  have pres : mid.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    rw [show mid = place (params m s) "d4" b from rfl,
      PointerLocal.prior _ _ (by rw [params_size]; omega)]
    simp [params,Method.frame,Method.Arg.attach]
  change mid.load (.loc ⟨m.blocks.size,0⟩) = _
  simp only [Memory.load,Memory.element,Memory.storageAt,h.nz,pres,↓reduceIte]
  rfl

private def saved (m : Memory) (s : Site) (q : Point) :=
  place (params m s) "d4" (filled "d4" .int (pointAddr q))

private theorem save (h : Ready m s q) (room : m.blocks.size + 2 ≤ 2^31) :
    Exec p Source.save (localMem s .none m) (saved m s q) := by
  refine PointerLocal.declare (m := params m s) (by rw [params_size]; omega)
    (by rw [params_size]; omega) ?_
  rw [← point_ptr]
  exact (inside h _).read "17:19"

private theorem clear (h : Ready m s q) :
    Exec p (Source.write "18:5" (Source.null "18:11")) (saved m s q) (saved (set m s q none) s q) := by
  have step := (inside h (filled "d4" .int (pointAddr q))).write "18:5" (eval_null (p := p) "18:11")
  have old : Slot (params m s) s.field (s.image q) 0 (.ptr .int) .live (ptr q) :=
    h.cell.transport (Method.prior (arg := .none) h.layout.bound)
      (by simpa [params,Method.frame,Method.scope,Memory.constantFloor] using h.runtime)
  have commutes : put (params m s) s.field (s.image q) (ptr none) = params (set m s q none) s := by
    have lt := h.layout.bound
    have lt' : s.member < m.blocks.size + 1 := by omega
    simp [params,Method.frame,Method.Arg.attach,set,put,Site.field,Array.setIfInBounds,
      Array.set_push,lt,lt']
  rw [commute _ _ _ old,commutes] at step
  exact step

private theorem result (h : Ready m s none) :
    Eval p (Source.readVar "19:12" "d4") (saved m s q) (ptr q) (saved m s q) := by
  rw [point_ptr q]
  refine PointerLocal.read (m := params m s) (t := .int) (by rw [params_size]; omega) ?_
  simpa [params,Method.frame,Method.scope,Memory.constantFloor] using h.runtime

theorem release (link : Header.Linked library p) (h : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (phase : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i releaseName order :: k) stack m)
      (.live k (ptr q :: vs) (releaseMem m s q)) := by
  refine (start (arg := .none) (ss := Source.releaseBody) (result := .ptr .int) h rfl
    (Source.release_def link) hd phase (by simp [Method.Arg.cost]; omega) trivial).trans ?_
  refine (save h space _ _).trans ((clear h _ _).trans ?_)
  refine (Arguments.ret (result (q := q) (h.write (r := none) trivial))).trans ?_
  have actions : (saved (set m s q none) s q).actions = [] := by
    simp [Memory.actions,saved,place,Memory.interleaveExits]
  refine (Arguments.jumpScope actions).trans ?_
  unfold saved
  rw [PointerLocal.leave]
  exact finish_padded (n := 1) (arg := .none) rfl

end Theseus.Library.Unique
