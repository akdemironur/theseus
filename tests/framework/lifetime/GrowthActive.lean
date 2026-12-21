import GrowthPrefix

/-! The temporary enters its destructor with every completed element
    and the backing table still live. Only after the guarded loop returns
    is the table deallocated. Only then are the scalar members torn down. -/
noncomputable section
namespace GrowthReplay
open Theseus Library Library.Mini Framework.LifetimeComposition Framework.LifetimeGrowth
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {s : Site} {q : Mini.State} {b : Budget}
    {k : Code} {vs : Stack}

def freeSlots := Stmt.eval (Source.freeSlots "160:5" "160:14")

/-- The exact live point at the table release instruction. In
    particular no element of the old prefix is still allocated. -/
structure AtFree (p : Program) (m mid : Memory) (s : Site) (q : Mini.State) (b : Budget)
    (k : Code) (vs : Stack) : Prop where
  run : Segment p (.live (Source.destroyBody.map Instr.exec ++ Destruction.rest s k) vs m)
    (.live (.exec freeSlots :: Destruction.rest s k) vs mid) (releases q.items)
  release : Reclaim m mid (2*q.size+1) (q.touches s) (inside q.items)
  exact : Expired m mid (inside q.items)
  empty : Ready mid s q.cleared .destroying
  charged : PlanAt mid q.plan (counted b q.items)
  this : Context mid s q.cleared

theorem beforeFree (link : Header.Linked library p) (h : Ready m s q .destroying)
    (ctx : Context m s q) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) :
    ∃ mid, AtFree p m mid s q b k vs := by
  let rest := Instr.drop :: .exec freeSlots :: Destruction.rest s k
  let i := Source.info "159:5" .void
  let ptr := Source.addr "159:5" ty (Source.self "159:5")
  have recv : Eval p ptr m (.ptr s.loc) m :=
    Object.addressOf ((ctx.inside h.vector).self _) h.layout.vector.direct.address
  have start : To p (.live (Source.destroyBody.map Instr.exec ++ Destruction.rest s k) vs m)
      (.live (.invoke i clearName [0] :: rest) (.ptr s.loc :: vs) m) := by
    refine To.step (u := .live (.eval (.call i clearName [ptr]) :: rest) vs m) rfl rfl ?_
    exact Arguments.call1.trans (recv _ _)
  obtain ⟨mid,run,change,after,charged⟩ := call (vs:=vs) (k:=rest) link h plan legal
    (.inr rfl) Destruction.dispatch room i
  have stop : To p (.live rest (.unit :: vs) mid)
      (.live (.exec freeSlots :: Destruction.rest s k) vs mid) := Segment.one rfl rfl
  exact ⟨mid,by simpa only [List.append_nil,List.nil_append] using start.trans (run.trans stop),
    change,fun _ => h.clear_exact after change,after,charged,
    ctx.keep change (fun _ => State.cleared_subset)⟩


theorem AtFree.releaseTable {mid : Memory} (atFree : AtFree p m mid s q b k vs) :
    ∃ out, Segment p (.live (Source.destroyBody.map Instr.exec ++ Destruction.rest s k) vs m)
        (.live (Destruction.rest s k) vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (q.touches s) q.dynamic ∧
      VectorAt out s q.cleared .destroying ∧ PlanAt out q.plan (counted b q.items) := by
  have ready := atFree.empty
  obtain ⟨out,gone,released⟩ := Backing.dropTable (p := p) (j := q.table) (cap := q.cap)
    ready.table ready.runtime "160:5" "160:14" ((atFree.this.inside ready.vector).loadData "160:14")
  have tail := released.mono (V := q.touches s) (F := fun i => q.cap ≠ 0 ∧ q.table = i)
    (fun _ hit => .inl (.inr (.inl hit))) (fun _ a => a)
  refine ⟨out,?_,(atFree.release.trans tail).mono (fun _ a => a) (fun _ d => Or.symm d),?_,?_⟩
  · simpa only [List.append_nil] using atFree.run.trans (gone _ _)
  · exact ready.vector.transport (fun j own lt => released.same j lt
      (fun hit => ready.layout.distinct j own (.inl hit))) released.runtime
  · exact atFree.charged.transport (fun j own lt => released.same j lt
      (fun hit => ready.layout.external j (.inr (.inl hit)) own)) released.runtime

def active (m : Memory) (s : Site) (k : Code) (vs : Stack) : Port :=
  ⟨Source.destroyBody.map Instr.exec ++ Destruction.rest s k,vs,.fall,
    localMem s .none (Destruction.during m s)⟩

theorem suffix (link : Header.Linked library p) (h : Ready m s q .destroying)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (room : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (Source.destroyBody.map Instr.exec ++ Destruction.rest s k)
          vs (localMem s .none m))
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+2) (q.touches s) (q.owns s) ∧
      PlanAt out q.plan (counted b q.items) := by
  obtain ⟨_,cursor⟩ := beforeFree (vs:=vs) (k:=k) link h.body h.context plan.vectorBody legal
    (by simp only [localMem,Memory.enter,Method.frame,Method.Arg.attach,Array.size_push]; omega)
  obtain ⟨mid,run,change,v,charged⟩ := cursor.releaseTable
  let clean := Method.restored m mid
  have layout := Destruction.restoreSite h v.layout
  have budget : PlanAt clean q.plan (counted b q.items) := charged.restore h.runtime
    (fun hit => h.outside (.inr hit))
  obtain ⟨out,step,release⟩ := layout.teardown (p := p) (k := .barrier :: k) (vs := vs)
  have finish : To p (.live (Destruction.rest s k) vs mid) (.live k vs out) := by
    refine (Method.finish_call (fn := dtorName) change h.outside (by decide)).trans ?_
    exact To.step rfl rfl (step.trans (Segment.one rfl rfl))
  have before := Method.restored_change change h.runtime
  have last := release.mono (V := q.touches s) (F := s.owns)
    (fun _ hit => .inl (.inl hit)) (fun _ a => a)
  refine ⟨out,?_,(before.trans last).mono (fun _ a => a) (fun _ d => Or.symm d),?_⟩
  · simpa only [List.append_nil] using run.trans finish
  · exact budget.transport (fun j own lt => release.same j lt
      (fun obj => h.layout.external j (.inl obj) own)) release.runtime


def request (m : Memory) (s : Site) (k : Code) (vs : Stack) : Port :=
  ⟨.destroy dtorName (.loc s.loc) :: k,vs,.fall,m⟩

structure Active (p : Program) (m : Memory) (s : Site) (q : Mini.State)
    (b : Budget) (k : Code) (vs : Stack) : Prop where
  run : Segment p (request m s k vs).state (active m s k vs).state [s.entry]
  ready : Ready (active m s k vs).mem s q .destroying
  plan : PlanAt (active m s k vs).mem q.plan b
  this : Context (active m s k vs).mem s q
  consume : ¬ Ready (active m s k vs).mem s q .live
  unreleased : (active m s k vs).mem.blocks[s.root]? ≠ some none
  pending : s.entry ∉ releases q.items

theorem enter (link : Header.Linked library p) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (room : m.blocks.size + 1 ≤ 2^31) :
    Active p m s q b k vs := by
  have start := h.layout.vector.direct.destroy (name := dtorName) (code := Source.destroy.body)
    (k := k) (vs := vs) rfl rfl rfl rfl (Source.destroy_def link) room
  obtain ⟨ready,current⟩ := Destruction.active h plan
  have beginBody : To p (.live (.exec Source.destroy.body :: .endCall dtorName .void ::
        .barrier :: Method.Direct.cleanup s.loc k) vs
        (Method.frame cls s.loc .none (Destruction.during m s))) (active m s k vs).state :=
    Arguments.seq.trans Arguments.block
  have body : Ready (active m s k vs).mem s q .destroying := ready.body
  have head := body.layout.vector.direct.present
  refine ⟨start.trans beginBody,ready.body,current.vectorBody,ready.context,?_,?_,
    (List.nodup_cons.mp (s.entries_once h.layout.legal.separate)).1⟩
  · intro again
    have found := head.symm.trans again.layout.vector.direct.present
    cases found
  · intro early
    cases head.symm.trans early

theorem retire (link : Header.Linked library p) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (room : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Active p m s q b k vs ∧
      Segment p (active m s k vs).state (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+2) (q.touches s) (q.owns s) ∧ Expired m out (q.owns s) ∧
      PlanAt out q.plan (counted b q.items) ∧
      ∀ γ, IndexedCut γ p (Framework.LifetimeGrowth.outside m (q.touches s))
        (request m s k vs) ⟨k,vs,.fall,out⟩ (Own s q b γ)
        (budget γ q.plan (counted b q.items)) (s.entry :: releases q.items) := by
  have entry := enter (k:=k) (vs:=vs) link h plan (by omega)
  have step := h.layout.vector.direct.during_change (W := q.touches s)
    (.inl (.inl (by simp [Site.owns,Site.loc])))
  obtain ⟨ready,current⟩ := Destruction.active h plan
  obtain ⟨out,run,change,charged⟩ := suffix (k := k) (vs := vs)
    link ready current legal (by simpa [Destruction.during,Method.Direct.during,OneField.replace]
      using room)
  have final := step.trans change
  rw [Nat.zero_add] at final
  have freed := final.mono (V:=q.touches s) (F:=q.owns s) (fun _ a => a) (fun _ a => .inr a)
  exact ⟨out,entry,run,freed,h.destroy_exact charged freed,charged,fun γ =>
    ⟨entry.run.trans run,reclaim freed,usingPlan.retire h plan charged freed.same⟩⟩

#print axioms retire
end GrowthReplay
