import Theseus.Library.Mini.GrowRestore
import Theseus.Library.Mini.GrowthPublish
import Theseus.Library.Mini.GrowthAbort
import Theseus.Library.Mini.CopyExit
import Theseus.Library.Queue.ClientArray

/-! Start the temporary and its scalar index. The plan is shared with the
original vector, while every object owned by the temporary is fresh. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def temp (m : Memory) (s : Site) (q : State) (n : Nat) (last : Addr) : Growth :=
  let a := frame m s n last
  ⟨⟨a.blocks,"d19",{},a.scopes⟩,q.plan,n⟩

def indexed (g : Growth) (j : Nat) : Scope :=
  {g.f.scheduled with
    names := ("d20",⟨j,0⟩) :: g.f.scheduled.names,
    owned := j :: g.f.scheduled.owned}

def prepared (g : Growth) (b : Budget) : Memory :=
  ⟨(g.result b).blocks.push (some (Copy.index 0)),indexed g (g.f.bs.size+9) :: g.f.rest⟩

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {q : State}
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
    Eval p (Source.deref "66:20" planTy (Source.load "66:21" Source.plan))
      g.f.destination (.loc q.plan.loc) g.f.destination ∧
    Eval p (Source.readVar "66:27" "d17") g.f.destination (.num n) g.f.destination := by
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
  exact ⟨Eval.dereference ((ctx.inside original.vector).loadPlan "66:21")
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
    Exec p Source.growIndex ⟨blocks,g.f.scheduled :: g.f.rest⟩
      ⟨blocks.push (some (Copy.index 0)),indexed g blocks.size :: g.f.rest⟩ :=
  Automatic.Site.declareInt (s := ⟨"d20",blocks,g.f.scheduled,g.f.rest⟩)
    (loc := "examples/library/mini_vector.hpp:67:13") (z := 0) nz lt (by unfold Fits; decide)

theorem init_index (h : PlanAt g.f.before g.r b) (room : g.f.bs.size+10 ≤ 2^31) :
    Exec p Source.growIndex (g.result b) (prepared g b) := by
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
    To p (.live (.exec Source.growTemp :: .exec Source.growIndex :: k) vs (frame m s n last).enter)
      (.live k vs (prepared (temp m s q n last) b)) := by
  let g := temp m s q n last
  have cap : g.f.bs.size+10 ≤ 2^31 := by simp [g,temp]; omega
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have evals := args (p := p) h n last
  refine (Growth.success (i := Source.info "66:16" ty) (k := .exec Source.growIndex :: k)
    link hp (by omega) rfl evals.1 evals.2 (fun _ _ => ordinary _ _) legal ok le).trans ?_
  exact init_index hp cap _ _

end Theseus.Library.Mini.Grow
