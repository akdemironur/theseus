import Theseus.Library.Mini.GrowthExit
import Theseus.Library.Mini.Members

/-! Allocation refusal occurs with all scalar members live. Unwinding
executes member cleanup, with no call to the incomplete object's user
destructor. All eight provisional blocks become holes. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {g : Growth} {m : Memory} {b : Budget} {k rest : Code} {vs : Stack} {p : Program}
  {i : Info} {j : Nat} {ref bound : Expr}

theorem abort_prior (lt : j < g.f.bs.size+7) :
    g.aborted.blocks[j]? = g.inside.blocks[j]? := by
  simp only [aborted,install,Method.padded,Object.holes,Array.getElem?_push,
    Array.size_push,inside_size]
  repeat' first | rfl | omega | split

theorem returning (g : Growth) : g.Returning g.aborted := by
  refine ⟨rfl,?_,?_⟩
  · rw [abort_prior (by simp [self])]; exact g.receiver 4
  · rw [abort_prior (by simp [arg])]; exact g.capacity 4

theorem failed_before (lt : j < g.table) :
    g.failed.blocks[j]? = (Method.padded g.f.before 8).blocks[j]? := by
  have sz : (Method.padded g.f.before 8).blocks.size = g.table := Method.padded_size
  simp only [failed,install,Array.getElem?_push,sz,ite_eq_right (Nat.ne_of_lt lt)]

theorem failed_prior (lt : j < g.f.bs.size) : g.failed.blocks[j]? = g.f.bs[j]? := by
  rw [failed_before (by unfold table; omega)]
  exact Object.holes_at lt 8

theorem failed_hole (lo : g.f.bs.size ≤ j) (hi : j < g.table) :
    g.failed.blocks[j]? = some none := by
  rw [failed_before hi]
  exact (Changes.holes g.f.before 8 (fun _ => False)).retired j lo
    (by change j < (Method.padded g.f.before 8).blocks.size; rw [Method.padded_size]; exact hi)

theorem failed_last (g : Growth) :
    g.failed.blocks[g.table]? = some (some (errorBlock 71)) := by
  have sz : (Method.padded g.f.before 8).blocks.size = g.table := Method.padded_size
  rw [← sz]
  exact installed _ _

theorem failed_spec (g : Growth) :
    g.exception.blocks.size = g.f.bs.size+9 ∧
    g.exception.blocks[g.f.bs.size+8]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, g.f.bs.size ≤ j → j < g.f.bs.size+8 → g.exception.blocks[j]? = some none) ∧
    (∀ j, j < g.f.bs.size → g.exception.blocks[j]? = g.f.bs[j]?) := by
  have eq : g.exception.blocks = g.failed.blocks := rfl
  rw [eq]
  exact ⟨by simp [Growth.failed,Dynamic.install,Method.padded_size,Fresh.before],
    g.failed_last,fun _ => Growth.failed_hole,fun _ => Growth.failed_prior⟩

theorem rollback_high (lo : g.f.bs.size+5 ≤ j) (hi : j < g.f.bs.size+9) :
    (g.close g.aborted).blocks[j]? = g.failed.blocks[j]? := by
  by_cases last : j = g.f.bs.size+8
  · subst j
    rw [show g.f.bs.size+8 = g.table from rfl,close_last,failed_last]
    have sz : (Method.padded g.inside 1).blocks.size = g.table := by
      rw [Method.padded_size,inside_size]; rfl
    rw [← sz]
    exact installed _ _
  rw [failed_hole (by omega) (by unfold table; omega)]
  have bound : g.aborted.blocks.size = g.f.bs.size+9 := by
    simp only [aborted,install,Array.size_push,Method.padded_size,inside_size]
  have fin : j = g.f.bs.size+5 ∨ j = g.f.bs.size+6 ∨ j = g.f.bs.size+7 := by omega
  rcases fin with rfl|rfl|rfl
  · simp [close,self,arg,bound]
  · simp [close,self,arg,bound]
  · simp only [close,arg,self,Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+5 ≠ g.f.bs.size+7),
      Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+6 ≠ g.f.bs.size+7)]
    simp only [aborted,install,Method.padded,Object.holes,Array.getElem?_push,Array.size_push,inside_size]
    repeat' first | rfl | omega | split

theorem abandon (plan : PlanAt g.f.before g.r b) :
    To p (.live (.destroyMembers (.loc g.f.site.loc) :: k) vs (g.close g.aborted))
      (.live k vs g.retired) := by
  let mid := g.close g.aborted
  have ready : VectorAt mid g.f.site g.initial .constructing := by
    refine (active plan).transport ?_ plan.destroyed.runtime
    intro j owned _
    have lt : j ≤ g.f.bs.size+4 := owned.2
    exact (close_prior (by omega)).trans (abort_prior (by omega))
  obtain ⟨out,path,change⟩ := ready.layout.teardown (p := p) (k := k) (vs := vs)
  have sz : mid.blocks.size = g.f.bs.size + 9 := by
    simp [mid,aborted,install,Method.padded,Object.holes]
  have eq : out = g.retired := by
    suffices blocks : out.blocks = g.failed.blocks from
      (show out = ⟨out.blocks,out.scopes⟩ from rfl).trans (by rw [blocks,change.scopes]; rfl)
    apply Array.ext_getElem?
    intro j
    by_cases live : j < g.f.bs.size
    · rw [change.same j (by omega) (fun h => Nat.not_le_of_gt live h.1)]
      exact (close_prior (by omega)).trans ((abort_prior (by omega)).trans
        ((g.earlier 4 j live).trans (failed_prior live).symm))
    by_cases owned : j ≤ g.f.bs.size+4
    · rw [change.freed j ⟨Nat.le_of_not_gt live,owned⟩]
      exact (failed_hole (by omega) (by unfold table; omega)).symm
    by_cases hi : j < mid.blocks.size
    · rw [change.same j hi (fun h => owned h.2)]
      exact rollback_high (by omega) (by omega)
    · have high : g.failed.blocks.size = g.f.bs.size+9 := by
        simp [failed,install,Method.padded,Object.holes,Fresh.before]
      rw [Array.getElem?_eq_none (by rw [change.size]; omega),Array.getElem?_eq_none (by omega)]
  exact eq ▸ path

theorem failure (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (zero : b.allocations = 0)
    (safe : escapesCleanup g.ex k = false) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.propagate g.ex :: .initLocal i g.f.binding g.f.site.loc :: k) vs g.retired) :=
  (raise link plan room type reference count ordinary zero safe).trans
    (g.returning.unwind.trans (abandon plan))

theorem failed_plan (plan : PlanAt g.f.before g.r b) :
    PlanAt g.retired g.r b :=
  plan.transport (fun _ _ lt => failed_prior lt) plan.destroyed.runtime

theorem failed_scope (empty : g.f.sc = {}) (next : nextUnwind g.ex k = .cleanup [.leave] rest) :
    To p (.live (.propagate g.ex :: .initLocal i g.f.binding g.f.site.loc :: k) vs g.retired)
      (.live (.propagate g.ex :: rest) vs g.exception) := by
  have clean : g.retired.actions = [] := by
    have none : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [retired,Memory.actions,Fresh.named,empty,none]
  have leave : g.retired.leave = g.exception := by
    simp only [Memory.leave,retired,Fresh.named,empty]
    change Method.release g.exception g.f.bs.size = _
    have hole : g.exception.blocks[g.f.bs.size]? = some none :=
      failed_hole (g := g) (Nat.le_refl _) (by simp [table])
    have sz : g.exception.blocks.size = g.f.bs.size+9 := by
      simp [exception,install,Method.padded,Object.holes]
    simp only [Method.release,hole,Memory.expire,sz]
    rw [Memory.retire,hole]
  rw [← leave]
  exact Arguments.propagate (by exact next) clean

end Theseus.Library.Mini.Growth
