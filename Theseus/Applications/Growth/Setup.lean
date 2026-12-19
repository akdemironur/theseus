import Theseus.Framework.Retirement
import Theseus.Applications.Growth.Invariant
import Theseus.Applications.Growth.Parameters
import Theseus.Library.Mini.GrowthPublish
import Theseus.Library.Mini.GrowthAbort
import Theseus.Library.Queue.ClientArray

/-! Construct the temporary, issue the index slot and establish both ends
of the invariant. Calls use the separate table-constructor segment. -/
namespace Theseus.Applications.Rebuild
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed

abbrev Scan.ScopeOf (m : Memory) (t : Site) (j : Nat) := Framework.Retirement.Pair m j t.root dtorName

def temp (m : Memory) (s : Site) (q : Mini.State) (n : Nat) (last : Addr) : Growth :=
  let a := frame m s n last
  ⟨⟨a.blocks,Syntax.tmp.1.id,{},a.scopes⟩,q.plan,n⟩

def indexed (g : Growth) (j : Nat) : Scope :=
  {g.f.scheduled with
    names := (Syntax.idx.1.id,⟨j,0⟩) :: g.f.scheduled.names,
    owned := j :: g.f.scheduled.owned}

def prepared (g : Growth) (b : Budget) : Memory :=
  ⟨(g.result b).blocks.push (some (Scan.index 0)),indexed g (g.f.bs.size+9) :: g.f.rest⟩

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {q : Mini.State}
  {p : Program} {k : Code} {vs : Stack} {g : Growth}

theorem temp_plan (h : PlanAt m q.plan b) :
    PlanAt (temp m s q n last).f.before q.plan b := (plan h).enter

theorem bounds (hit : g.state.owns g.f.site j) :
    g.f.bs.size ≤ j ∧ j ≤ g.table := by
  rcases hit with site|⟨_,rfl⟩|⟨_,mem,_⟩
  · have hi : j ≤ g.f.bs.size+4 := site.2
    exact ⟨site.1,by unfold Growth.table; omega⟩
  · exact ⟨by simp [Growth.state,Growth.table],Nat.le_refl _⟩
  · cases mem

theorem args (h : Ready m s q) (n : Nat) (last : Addr) :
    let g := temp m s q n last
    Eval p Syntax.plan
      g.f.destination (.loc q.plan.loc) g.f.destination ∧
    Eval p Syntax.width g.f.destination (.num n) g.f.destination := by
  let g := temp m s q n last
  have prior' (j : Nat) (lt : j < (frame m s n last).blocks.size) :
      g.f.destination.blocks[j]? = (frame m s n last).blocks[j]? := by
    simp only [Fresh.destination,g,temp,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]
  have rt : g.f.destination.constantFloor = none := runtime (n := n) (last := last) (s := s) h.runtime
  have original : Ready g.f.destination s q :=
    (ready (n := n) (last := last) h).extend prior' rt
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have ctx : Context g.f.destination s q :=
    ⟨m.blocks.size,rfl,by omega,h.outside,(prior' _ (by simp)).trans self⟩
  have read := (capacity (s := s) (n := n) (last := last) h.runtime).transport
    (out := g.f.destination) (prior' _ (by simp)) rt
  exact ⟨Eval.dereference ((ctx.inside original.vector).loadPlan (cpp_position% Syntax.owner))
    original.layout.plan.direct.designate,eval_read (Eval.var rfl) read (by intro hx; cases hx)⟩

theorem prepare_size (h : PlanAt g.f.before g.r b) :
    (prepared g b).blocks.size = g.f.bs.size+10 := by
  simp [prepared,Growth.result_size h]

theorem prepare_prior (lt : j < (g.result b).blocks.size) :
    (prepared g b).blocks[j]? = (g.result b).blocks[j]? := by
  simp [prepared,Array.getElem?_push,Nat.ne_of_lt lt]

theorem prepare_earlier (h : PlanAt g.f.before g.r b)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
    (prepared g b).blocks[j]? = g.f.bs[j]? :=
  (prepare_prior (by rw [Growth.result_size h]; omega)).trans ((Growth.created h).other j lt no)

private theorem index_step (g : Growth) (blocks : Array (Option Block))
    (nz : blocks.size ≠ 0) (lt : blocks.size < 2^31) :
    Exec p Syntax.cursor ⟨blocks,g.f.scheduled :: g.f.rest⟩
      ⟨blocks.push (some (Scan.index 0)),indexed g blocks.size :: g.f.rest⟩ :=
  Automatic.Site.declareInt (s := ⟨Syntax.idx.1.id,blocks,g.f.scheduled,g.f.rest⟩)
    (loc := Syntax.idx.2.info.atLoc) (z := 0) nz lt (by unfold Fits; decide)

theorem init_index (h : PlanAt g.f.before g.r b) (room : g.f.bs.size+10 ≤ 2^31) :
    Exec p Syntax.cursor (g.result b) (prepared g b) := by
  have sz := Growth.result_size h
  have eq : g.result b = ⟨(g.result b).blocks,g.f.scheduled :: g.f.rest⟩ := by
    rw [← (Growth.created h).scopes]
  unfold prepared
  generalize g.result b = m at sz eq ⊢
  rw [eq,← sz]
  exact index_step g m.blocks (by omega) (by omega)

theorem prepare (link : Header.Linked library p) (h : Ready m s q) (budget : PlanAt m q.plan b)
    (room : m.blocks.size+13 ≤ 2^31) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (le : n ≤ limit) (ordinary : Object.Ordinary k) :
    To p (.live (.exec Syntax.create :: .exec Syntax.cursor :: k) vs (frame m s n last).enter)
      (.live k vs (prepared (temp m s q n last) b)) := by
  let g := temp m s q n last
  have cap : g.f.bs.size+10 ≤ 2^31 := by simp [g,temp]; omega
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have evals := args (p := p) h n last
  refine (Growth.success (i := Syntax.tmp.2.info) (k := .exec Syntax.cursor :: k)
    link hp (by omega) rfl evals.1 evals.2 (fun _ _ => ordinary _ _) legal ok le).trans ?_
  exact init_index hp cap _ _

theorem prepare_runtime (h : PlanAt g.f.before g.r b) :
    (prepared g b).constantFloor = none := by
  have rt := h.destroyed.runtime
  simp only [Memory.constantFloor,prepared,indexed,Fresh.scheduled,Memory.schedule,
    Fresh.named,Fresh.before] at rt ⊢
  exact rt

theorem prepare_slot (h : PlanAt g.f.before g.r b) :
    Slot (prepared g b) ⟨g.f.bs.size+9,0⟩ (Scan.index 0) 0 .int .live (.num 0) := by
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
    Scan.ScopeOf (prepared g b) g.f.site (g.f.bs.size+9) := by
  refine ⟨indexed g (g.f.bs.size+9),g.f.rest,rfl,?_,?_⟩
  · simp [indexed,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,Site.loc,empty]
  · simp [indexed,Fresh.scheduled,Memory.schedule,Fresh.named,empty]; rfl

theorem prepare_receiver (h : Ready m s q) (budget : PlanAt m q.plan b) (n : Nat) (last : Addr) :
    let g := temp m s q n last
    ∃ a : Nat, (prepared g b).lookup "this" = .ok (.loc ⟨a,0⟩) ∧ a ≠ 0 ∧
      ¬q.touches s a ∧ ¬Scan.writes g.f.site g.state (g.f.bs.size+9) a ∧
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
    Scan.Frame (prepared g b) s q g.f.site g.state (g.f.bs.size+9) (b.spend .allocation) := by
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

end Theseus.Applications.Rebuild
