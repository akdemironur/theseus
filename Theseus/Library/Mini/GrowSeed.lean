import Theseus.Library.Mini.GrowPrepare

/-! Establish the actual loop invariant after constructing an empty
temporary, charging the plan once and declaring the local index. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {q : State}
  {p : Program} {k : Code} {vs : Stack} {g : Growth}

theorem prepare_runtime (h : PlanAt g.f.before g.r b) :
    (prepared g b).constantFloor = none := by
  have rt := h.destroyed.runtime
  simp only [Memory.constantFloor,prepared,indexed,Fresh.scheduled,Memory.schedule,
    Fresh.named,Fresh.before] at rt ⊢
  exact rt

theorem prepare_slot (h : PlanAt g.f.before g.r b) :
    Slot (prepared g b) ⟨g.f.bs.size+9,0⟩ (Copy.index 0) 0 .int .live (.num 0) := by
  refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,prepare_runtime h⟩
  simp only [prepared,Array.getElem?_push,Growth.result_size h,ite_true]

theorem prepare_plan (h : PlanAt g.f.before g.r b) :
    PlanAt (prepared g b) g.r (b.spend .allocation) :=
  (Growth.result_plan h).transport (fun _ _ lt => prepare_prior lt) (prepare_runtime h)

theorem prepare_tmp (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (le : g.cap ≤ limit) :
    Ready (prepared g b) g.f.site g.state :=
  (Growth.result_ready h pos le).extend (fun _ lt => prepare_prior lt) (prepare_runtime h)

theorem prepare_old (h : Ready g.f.before s q) (plan : PlanAt g.f.before g.r b)
    (eq : g.r = q.plan) : Ready (prepared g b) s q := by
  have pl : PlanLayout (prepared g b) q.plan := eq ▸ (prepare_plan plan).layout
  exact h.replan pl (fun j hit lt =>
    prepare_earlier plan lt (fun own => h.layout.external j hit (eq ▸ own)))

theorem prepare_scope (empty : g.f.sc = {}) :
    Copy.ScopeOf (prepared g b) g.f.site (g.f.bs.size+9) := by
  refine ⟨indexed g (g.f.bs.size+9),g.f.rest,rfl,?_,?_⟩
  · simp [indexed,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,Site.loc,empty]
  · simp [indexed,Fresh.scheduled,Memory.schedule,Fresh.named,empty]

theorem prepare_receiver (h : Ready m s q) (budget : PlanAt m q.plan b) (n : Nat) (last : Addr) :
    let g := temp m s q n last
    ∃ a : Nat, (prepared g b).lookup "this" = .ok (.loc ⟨a,0⟩) ∧ a ≠ 0 ∧
      ¬q.touches s a ∧ ¬Copy.writes g.f.site g.state (g.f.bs.size+9) a ∧
      (prepared g b).blocks[a]? = some (some (Method.self cls s.loc)) := by
  intro g
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have sz : g.f.bs.size = m.blocks.size+3 := size
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  refine ⟨m.blocks.size,rfl,by omega,h.outside,?_,?_⟩
  · rintro ((obj|pl)|eq)
    · exact Nat.not_le_of_lt (by omega) (bounds obj).1
    · exact h.outside (.inr pl)
    · omega
  · exact (prepare_earlier hp (by omega) (fun hit => h.outside (.inr hit))).trans self

theorem seed (h : Ready m s q) (budget : PlanAt m q.plan b) (legal : b.Legal)
    (pos : 0 < n) (le : n ≤ limit) (space : q.size ≤ n) (last : Addr) :
    let g := temp m s q n last
    Copy.Frame (prepared g b) s q g.f.site g.state (g.f.bs.size+9) (b.spend .allocation) := by
  intro g
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have old : Ready g.f.before s q := (ready h).enter
  have fresh (j : Nat) (obj : q.touches s j) : j < g.f.bs.size := old.present obj
  refine ⟨prepare_old old hp rfl,prepare_tmp hp pos le,prepare_plan hp,legal.spend _,rfl,
    space,Nat.zero_le _,rfl,?_,rfl,?_,prepare_slot hp,⟨?_,?_⟩,prepare_receiver h budget n last⟩
  · exact fun j hit obj => Nat.not_le_of_lt (fresh j (.inl hit)) (bounds obj).1
  · rfl
  · intro hit
    have lt := fresh _ hit
    omega
  · rintro (obj|pl)
    · have hi := (bounds obj).2
      unfold Growth.table at hi
      omega
    · have lt := fresh _ (.inr pl)
      omega

end Theseus.Library.Mini.Grow
