import GrowthOperation

/-! At the guard of the actual clear loop, consume one constructed
    element and return the smaller prefix. These cuts also apply inside
    the vector destructor, where the receiver has phase destroying. -/
noncomputable section
namespace GrowthReplay
open Theseus Library Library.Mini Framework.LifetimeComposition Framework.LifetimeGrowth
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Protects (o : Outside) (m : Memory) (s : Site) (q : Mini.State) : Prop :=
  o.scopes <:+ m.scopes ∧ ∀ j, o.protects j → j < m.blocks.size ∧ ¬ q.touches s j

def batch (s : Site) (q : Mini.State) (b : Budget) :=
  resources s q ++ planBatch q.plan b

variable {p : Program} {m out : Memory} {s : Site} {q : Mini.State} {b : Budget}
    {phase : Phase} {x : Item} {k : Code} {vs : Stack} {o : Outside} {γ : GName}

theorem unique (h : Ready m s q phase) : ((batch s q b).map Prod.fst).Nodup := by
  rw [batch,List.map_append,List.nodup_append]
  refine ⟨resources.unique h.layout,planBatch.unique _ _,?_⟩
  rintro a ha c hc rfl
  exact h.layout.external _ (resources.member ha) (planBatch.member hc)

/-- Release the last item and reissue only live tickets, including a
    distinct cell key for each slot in the single shared table block. -/
theorem retirement (link : Header.Linked library p) (h : Ready m s (q.push x) phase)
    (ctx : Context m s (q.push x)) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (ok : phase = .live ∨ phase = .destroying) (dispatch : Dispatch s phase k)
    (keep : Protects o m s (q.push x)) (room : m.blocks.size + 2 ≤ 2^31) :
    ∃ out, Reclaim m out 2 ((q.push x).touches s) x.owns ∧
      Ready out s q phase ∧ PlanAt out q.plan b.record ∧ Protects o out s q ∧
      (∀ j, Occupied m j ∧ out.blocks[j]? = some none ↔ x.owns j) ∧
      ∀ γ, IndexedCut γ p o ⟨Clear.test ++ k,vs,.fall,m⟩ ⟨Clear.test ++ k,vs,.fall,out⟩
        (tickets γ (batch s (q.push x) b)) (tickets γ (batch s q b.record)) [x.entry] := by
  have check := Clear.guard (p := p) h ctx
  rw [State.push_size,decide_eq_true (by omega : ((q.size+1 : Nat) : Int) > 0)] at check
  have start : To p (.live (Clear.test ++ k) vs m)
      (.live (.exec Source.iteration :: Clear.again :: k) vs m) :=
    (check _ _).trans (To.choose (b := true) rfl)
  obtain ⟨out,run,step,after,charged⟩ :=
    Clear.iteration (vs := vs) link h ctx plan legal ok dispatch room
  have subset : ∀ j, q.touches s j → (q.push x).touches s j :=
    fun _ hit => State.touches_push.mpr (.inl hit)
  have next : Protects o out s q := by
    refine ⟨by rw [step.scopes]; exact keep.1,?_⟩
    intro j hit
    obtain ⟨lt,no⟩ := keep.2 _ hit
    exact ⟨by rw [step.size]; omega, fun t => no (subset _ t)⟩
  refine ⟨out,step,after,charged,next,fun _ => h.pop_exact after step,fun γ =>
    ⟨start.trans run,⟨keep.1,next.1,fun j hit => step.same j (keep.2 _ hit).1 (keep.2 _ hit).2⟩,?_⟩⟩
  have cover := (resources.covers h).append (planBatch.covers plan)
  exact heap.exchange cover (unique (b := b.record) after)
    (fun _ _ mem => (List.mem_append.mp mem).elim (resources.valid after) (planBatch.valid charged))
    (by
      intro a mem
      rw [batch,List.map_append,List.mem_append] at mem
      exact .inl (subset _ (mem.imp resources.member planBatch.member))) step.same after.runtime


/-- The decreasing suffix is counted only after a whole iteration.
    Ready at each cut certifies every remaining ItemAt and the pointer
    table for the next guard. Caller obligations stay fixed throughout. -/
theorem prefixRun (link : Header.Linked library p) (h : Ready m s q phase)
    (ctx : Context m s q) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (ok : phase = .live ∨ phase = .destroying) (dispatch : Dispatch s phase k)
    (keep : Protects o m s q) (room : m.blocks.size + 2*q.size ≤ 2^31) :
    ∃ out, Reclaim m out (2*q.size) (q.touches s) (inside q.items) ∧
      Ready out s q.cleared phase ∧ PlanAt out q.plan (counted b q.items) ∧
      ∀ γ, IndexedCut γ p o ⟨Clear.test ++ k,vs,.fall,m⟩ ⟨k,vs,.fall,out⟩
        (tickets γ (batch s q b)) (tickets γ (batch s q.cleared (counted b q.items)))
        (releases q.items) := by
  induction q using State.fromLast generalizing m b with
  | empty r j c =>
    refine ⟨m,(Reclaim.refl h.runtime).mono (fun _ a => a) (by simp [inside]),h,plan,
      fun _ => ⟨(Clear.guard h ctx _ _).trans (To.choose (b := false) rfl),
        ⟨keep.1,keep.1,fun _ _ => rfl⟩,?_⟩⟩
    simp only [State.cleared,counted_empty]
    iintro H
    imodintro
    iexact H
  | push q x ih =>
    rw [State.push_size] at room
    obtain ⟨mid,step,after,charged,next,_,cut⟩ :=
      retirement (vs:=vs) link h ctx plan legal ok dispatch keep (by omega)
    have subset : ∀ j, q.touches s j → (q.push x).touches s j :=
      fun _ hit => State.touches_push.mpr (.inl hit)
    obtain ⟨out,tail,done,final,rest⟩ :=
      ih after (ctx.keep step subset) charged legal.record next (by rw [step.size]; omega)
    rw [show (q.push x).items = q.items ++ [x] from rfl,counted_push,releases_push]
    refine ⟨out,?_,done,final,fun γ => (cut γ).bind (rest γ)⟩
    rw [State.push_size,show 2*(q.size+1) = 2 + 2*q.size by omega]
    have suffix := tail.mono (F := inside q.items) subset (fun _ a => a)
    exact (step.trans suffix).mono (fun _ a => a) (fun _ t => (State.inside_push.mp t).symm)


theorem call (link : Header.Linked library p) (h : Ready m s q phase)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (ok : phase = .live ∨ phase = .destroying)
    (dispatch : Dispatch s phase k) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) (i : Info) :
    ∃ out, Segment p (.live (.invoke i clearName [0] :: k) (.ptr s.loc :: vs) m)
        (.live k (.unit :: vs) out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (q.touches s) (inside q.items) ∧
      Ready out s q.cleared phase ∧ PlanAt out q.plan (counted b q.items) := by
  let rest := Instr.leave :: .endCall clearName .void :: .barrier :: k
  have current := h.layout.vector.direct
  have start : To p (.live (.invoke i clearName [0] :: k) (.ptr s.loc :: vs) m)
      (.live (Clear.test ++ rest) vs (localMem s .none m)) := by
    refine (Method.enter_checked (arg := .none) (code := Source.clear.body) (cls := cls)
      (result := .void) (barrier := true) rfl (Source.clear_def link) (dispatch current) h.runtime
      (by change m.blocks.size + 1 ≤ 2^31; omega) trivial current.mostDerived (current.checkCall ok)
      current.recordName rfl).trans ?_
    exact Arguments.seq.trans (Arguments.block.trans (Segment.one rfl rfl))
  have safe : Protects (Framework.LifetimeGrowth.outside (localMem s .none m) (q.touches s))
      (localMem s .none m) s q := ⟨List.suffix_refl _,fun _ hit => hit⟩
  obtain ⟨out,change,after,charged,cut⟩ := prefixRun (k := rest) (vs := vs)
    link h.body h.context plan.vectorBody legal ok dispatch safe
    (by simp only [localMem,Memory.enter,Method.frame,Method.Arg.attach,Array.size_push]; omega)
  refine ⟨Method.restored m out,?_,Method.restored_change change h.runtime,
    after.restore h.runtime (fun hit => h.outside (State.cleared_subset hit)),
    charged.restore h.runtime (fun hit => h.outside (.inr hit))⟩
  have finish : To p (.live rest vs out)
      (.live k (.unit :: vs) (Method.restored m out)) :=
    Method.finish_call change h.outside (by decide)
  simpa only [List.append_nil,List.nil_append] using start.trans ((cut 0).path.trans finish)

end GrowthReplay
