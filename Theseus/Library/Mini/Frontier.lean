import Theseus.Library.Mini.Prefix
import Theseus.Library.Mini.GrowthPublish

/-! The copy frontier records exactly which new blocks may still be
live. An optional append extends it on success and only adds holes
on refusal. The only source parameter is the cursor identifier. -/
namespace Theseus.Library.Mini.Prefix
open Logic Logic.Indexed

def indexed (cursor : String) (g : Growth) (j : Nat) : Scope :=
  {g.f.scheduled with
    names := (cursor,⟨j,0⟩) :: g.f.scheduled.names,
    owned := j :: g.f.scheduled.owned}

def prepared (cursor : String) (g : Growth) (b : Budget) : Memory :=
  ⟨(g.result b).blocks.push (some (index cursor 0)),indexed cursor g (g.f.bs.size+9) :: g.f.rest⟩

abbrev idx (g : Growth) := g.f.bs.size+9

structure Frontier (cursor : String) (g : Growth) (m : Memory) (v : State) (d : Nat) : Prop where
  scopes : m.scopes = indexed cursor g (idx g) :: g.f.rest
  size : m.blocks.size = g.f.bs.size+10+7*v.size+d
  shared : v.plan = g.r
  cap : v.cap = g.cap
  table : v.table = g.table
  old : ∀ j, j < g.f.bs.size → ¬g.r.owns j → m.blocks[j]? = g.f.bs[j]?
  fresh : ∀ j, v.owns g.f.site j → g.f.bs.size ≤ j
  outside : ¬v.touches g.f.site (idx g)
  holes : ∀ j, g.f.bs.size ≤ j → j < m.blocks.size → j ≠ idx g →
    ¬v.owns g.f.site j → m.blocks[j]? = some none

variable {cursor : String} {m mid out : Memory} {s : Site} {q v : State} {j : Nat} {g : Growth} {a d : Nat}
  {b c : Budget} {n : Nat} {last : Addr}

theorem bounds (hit : g.state.owns g.f.site j) :
    g.f.bs.size ≤ j ∧ j ≤ g.table := by
  rcases hit with site|⟨_,rfl⟩|⟨_,mem,_⟩
  · have hi : j ≤ g.f.bs.size+4 := site.2
    exact ⟨site.1,by unfold Growth.table; omega⟩
  · exact ⟨by simp [Growth.state,Growth.table],Nat.le_refl _⟩
  · cases mem

theorem prepare_size (h : PlanAt g.f.before g.r b) :
    (prepared cursor g b).blocks.size = g.f.bs.size+10 := by
  simp [prepared,Growth.result_size h]

theorem prepare_prior (lt : j < (g.result b).blocks.size) :
    (prepared cursor g b).blocks[j]? = (g.result b).blocks[j]? := by
  simp [prepared,Array.getElem?_push,Nat.ne_of_lt lt]

theorem prepare_earlier (h : PlanAt g.f.before g.r b)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
    (prepared cursor g b).blocks[j]? = g.f.bs[j]? :=
  (prepare_prior (by rw [Growth.result_size h]; omega)).trans ((Growth.created h).other j lt no)

theorem prepare_runtime (h : PlanAt g.f.before g.r b) :
    (prepared cursor g b).constantFloor = none := by
  have rt := h.destroyed.runtime
  simp only [Memory.constantFloor,prepared,indexed,Fresh.scheduled,Memory.schedule,
    Fresh.named,Fresh.before] at rt ⊢
  exact rt

theorem prepare_slot (h : PlanAt g.f.before g.r b) :
    Slot (prepared cursor g b) ⟨g.f.bs.size+9,0⟩ (index cursor 0) 0 .int .live (.num 0) := by
  refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,prepare_runtime (cursor := cursor) h⟩
  simp only [prepared,Array.getElem?_push,Growth.result_size h,ite_true]

theorem prepare_plan (h : PlanAt g.f.before g.r b) :
    PlanAt (prepared cursor g b) g.r (b.spend .allocation) :=
  (Growth.result_plan h).transport (fun _ _ lt => prepare_prior (cursor := cursor) lt) (prepare_runtime (cursor := cursor) h)

theorem prepare_tmp (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (le : g.cap ≤ limit) :
    Ready (prepared cursor g b) g.f.site g.state :=
  (Growth.result_ready h pos le).extend (fun _ lt => prepare_prior (cursor := cursor) lt) (prepare_runtime (cursor := cursor) h)

theorem prepare_old (h : Ready g.f.before s q) (plan : PlanAt g.f.before g.r b)
    (eq : g.r = q.plan) : Ready (prepared cursor g b) s q := by
  have pl : PlanLayout (prepared cursor g b) q.plan := eq ▸ (prepare_plan (cursor := cursor) plan).layout
  exact h.replan pl (fun j hit lt =>
    prepare_earlier (cursor := cursor) plan lt (fun own => h.layout.external j hit (eq ▸ own)))

theorem prepare_retired (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size+5 ≤ j) (hi : j < g.table) : (prepared cursor g b).blocks[j]? = some none := by
  have lt : j < (g.result b).blocks.size := by
    rw [Growth.result_size h]
    unfold Growth.table at hi
    omega
  exact (prepare_prior (cursor := cursor) lt).trans ((Growth.created h).retired j lo hi)

theorem Frontier.of_progress {tmp : String} (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap)
    (step : Progress ⟨tmp,cursor⟩ (prepared cursor g b) m s q g.f.site g.state v (idx g) c a d)
    (shared : q.plan = g.r) : Frontier cursor g m v d := by
  have sz := prepare_size (cursor := cursor) h
  have old (j : Nat) (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
      ¬writes g.f.site g.state (idx g) j := by
    rintro ((temp|plan)|eq)
    · exact Nat.not_le_of_lt lt (bounds temp).1
    · exact no plan
    · unfold idx at eq; omega
  have count : v.size = a := by simpa [Growth.state,State.size] using step.size
  have cap : v.cap = g.cap := step.cap
  have table : v.table = g.table := step.table
  refine ⟨step.effect.scopes,by rw [step.effect.size,sz,count]; omega,step.frame.shared.trans shared,
    cap,table,?_,?_,step.frame.outside.2,?_⟩
  · exact fun j lt no => (step.effect.same j (by omega) (old j lt no)).trans
      (prepare_earlier (cursor := cursor) h lt no)
  · rintro j (site|⟨_,eq⟩|item)
    · exact site.1
    · rw [← eq,table]; simp [Growth.table]
    rcases step.fresh j item with ⟨_,mem,_⟩|high
    · cases mem
    · omega
  · intro j lo hi ne no
    rcases Nat.lt_or_ge j (prepared cursor g b).blocks.size with lt|ge
    · have site : ¬g.f.site.owns j := fun own => no (.inl own)
      have above : g.f.bs.size+5 ≤ j :=
        Nat.lt_of_not_ge (fun le => site ⟨lo,le⟩)
      have diff : g.table ≠ j :=
        fun eq => no (.inr (.inl ⟨by rw [cap]; omega,table.trans eq⟩))
      unfold Growth.table at diff
      unfold idx at ne
      exact step.effect.dead j (prepare_retired (cursor := cursor) h above (by unfold Growth.table; omega))
    exact step.effect.holes j ge hi (fun hit => no (.inr (.inr hit)))

theorem Frontier.apart (a : Frontier cursor g m v d) (h : Ready g.f.before s q) :
    ∀ j, q.owns s j → ¬v.owns g.f.site j :=
  fun _ hit own => Nat.not_le_of_lt (h.present (.inl hit)) (a.fresh _ own)

theorem Frontier.away (a : Frontier cursor g m v d)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) : ¬v.touches g.f.site j := by
  rintro (hit|pl)
  · exact Nat.not_le_of_lt lt (a.fresh _ hit)
  · exact no (a.shared ▸ pl)

theorem Frontier.lower (a : Frontier cursor g mid v d) : g.f.bs.size+10 ≤ mid.blocks.size := by
  rw [a.size]; omega

variable {x : Item}

theorem Frontier.refused (a : Frontier cursor g mid v 0) (step : Changes mid out d v.plan.owns) :
    Frontier cursor g out v d := by
  have sz := a.size
  have low := a.lower
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,sz,Nat.add_zero],a.shared,a.cap,a.table,
    ?_,a.fresh,a.outside,?_⟩
  · exact fun j lt no => (step.same j (by omega) (fun hit => no (a.shared ▸ hit))).trans
      (a.old j lt no)
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne free)
  · exact step.retired j ge hi

theorem Frontier.pushed (a : Frontier cursor g mid v 0)
    (step : Added mid out 7 (v.touches g.f.site) (Append.nextItem mid x).owns) :
    Frontier cursor g out (v.push (Append.nextItem mid x)) 0 := by
  have low := a.lower
  have new (j : Nat) (hit : (Append.nextItem mid x).owns j) : mid.blocks.size ≤ j := by
    simp only [Append.nextItem,Item.owns] at hit
    omega
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,a.size,State.push_size]; omega,
    a.shared,a.cap,a.table,?_,?_,?_,?_⟩
  · exact fun j lt no => (step.same j (by omega) (a.away lt no)).trans (a.old j lt no)
  · intro j hit
    rcases State.owns_push.mp hit with old|append
    · exact a.fresh j old
    · have := new _ append
      omega
  · intro hit
    rcases State.touches_push.mp hit with old|append
    · exact a.outside old
    · have := new _ append
      unfold idx at this
      omega
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne (fun hit => free (State.owns_push.mpr (.inl hit))))
  · exact step.holes j ge hi (fun hit => free (State.owns_push.mpr (.inr hit)))

end Theseus.Library.Mini.Prefix
