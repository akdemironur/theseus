import Theseus.Library.Mini.ExactRemoval

/-! Common prefix of move assignment and the destructor. First release
the live elements, then the empty table if non-null. The resulting raw
fields are usable for assignment or teardown, never element access. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic

variable {p : Program} {m : Memory} {s : Site} {q : State} {b : Budget}
  {phase : Phase} {k : Code} {vs : Stack} {j cap : Nat}

theorem Backing.dropTable (h : Backing m j [] cap) (rt : m.constantFloor = none)
    (pos arg : String) (ptr : Eval p (Source.load arg Source.data) m (.ptr ⟨j,0⟩) m) :
    ∃ out, Exec p (.eval (Source.freeSlots pos arg)) m out ∧
      Reclaim m out 0 (fun i => cap ≠ 0 ∧ j = i) (fun i => cap ≠ 0 ∧ j = i) := by
  cases h with
  | zero =>
    refine ⟨m,Exec.discard (delete_null (arr := true) ptr),?_⟩
    exact (Reclaim.refl rt).mono (fun _ a => a) (by simp)
  | live t =>
    have hit := t.table.allocated.present
    have size := released_size m j
    refine ⟨released m j,Exec.discard (t.deallocate pos arg ptr),rfl,rt,size,by omega,?_,?_,?_⟩
    · intro i dead
      refine (released_other _ ?_).trans dead
      rintro rfl
      cases hit.symm.trans dead
    · rintro i ⟨_,rfl⟩
      exact released_at hit
    · intro i _ outside
      exact released_other _ (fun eq => outside ⟨Nat.ne_of_gt t.positive,eq.symm⟩)

def Source.discard (callPos freePos arg : String) : List Stmt := [
  .eval (.call (Source.info callPos .void) clearName
    [Source.addr callPos ty (Source.self callPos)]),
  .eval (Source.freeSlots freePos arg)]

theorem discard (link : Header.Linked library p) (h : Ready m s q phase)
    (ctx : Context m s q) (plan : PlanAt m q.plan b)
    (legal : b.Legal) (ok : phase = .live ∨ phase = .destroying)
    (dispatch : Dispatch s phase k) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31)
    (callPos freePos arg : String) :
    ∃ out, Segment p (.live ((Source.discard callPos freePos arg).map Instr.exec ++ k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (q.touches s) q.dynamic ∧
      VectorAt out s q.cleared phase ∧ PlanAt out q.plan (counted b q.items) := by
  let free := Stmt.eval (Source.freeSlots freePos arg)
  let rest := Instr.drop :: .exec free :: k
  let i := Source.info callPos .void
  let ptr := Source.addr callPos ty (Source.self callPos)
  have recv : Eval p ptr m (.ptr s.loc) m :=
    Object.addressOf ((ctx.inside h.vector).self _) h.layout.vector.direct.address
  have start : To p (.live ((Source.discard callPos freePos arg).map Instr.exec ++ k) vs m)
      (.live (.invoke i clearName [0] :: rest) (.ptr s.loc :: vs) m) := by
    refine To.step (u := .live (.eval (.call i clearName [ptr]) :: rest) vs m) rfl rfl ?_
    exact Arguments.call1.trans (recv _ _)
  obtain ⟨mid,run,change,after,charged⟩ := clear (i := i) (order := [0]) (k := rest)
    (stack := .ptr s.loc :: vs) (vs := vs) link h plan legal ok rfl dispatch room
  have bound := ctx.keep change (next := q.cleared) (fun _ => State.cleared_subset)
  obtain ⟨out,gone,released⟩ := Backing.dropTable (p := p) (j := q.table) (cap := q.cap)
    after.table after.runtime freePos arg ((bound.inside after.vector).loadData arg)
  have stop : To p (.live rest (.unit :: vs) mid) (.live k vs out) :=
    To.step rfl rfl (gone _ _)
  have tail := released.mono (V := q.touches s) (F := fun i => q.cap ≠ 0 ∧ q.table = i)
    (fun _ hit => .inl (.inr (.inl hit))) (fun _ a => a)
  refine ⟨out,?_,(change.trans tail).mono (fun _ a => a) (fun _ d => Or.symm d),?_,?_⟩
  · simpa only [List.append_nil,List.nil_append] using start.trans (run.trans stop)
  · exact after.vector.transport (fun j own lt => released.same j lt
      (fun hit => h.layout.distinct j own (.inl hit))) released.runtime
  · exact charged.transport (fun j own lt => released.same j lt
      (fun hit => h.layout.external j (.inr (.inl hit)) own)) released.runtime

end Theseus.Library.Mini
