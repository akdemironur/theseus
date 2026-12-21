import tests.framework.JointDrain
import Theseus.Applications.ChainEnd
import Theseus.Library.IntList.ClearStep

/-! Clear inside ~IntList. The receiver is already being destroyed. Its
    pending member cleanup controls this invocation. Across the guard and
    body, retain the same cursor, balance and spatial change as JointDrain. -/
noncomputable section
namespace Theseus.Tests.JointDestructor
open Framework Logic Logic.Indexed Library Library.IntList IntList.Destructor
open Applications.Nodes Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {γ : GName} {p : Program} {m : Memory} {s : Site} {xs : List Node}
  {k : Code} {vs : Stack}

/-- Strengthen just the primitive execution obligations to allow arbitrary
    continuations. This requires both `Eval` and `Exec`. A proof of a method
    under ordinary receiver dispatch alone cannot be used here. -/
theorem walk {σ α β : Type} {D : JointLoop.Model σ α β} {point : JointLoop.Site p}
    {start z : JointLoop.Cursor σ α} (laws : D.Laws γ point)
    (test : ∀ x, D.Live x →
      Eval p point.test (D.store x) (boolean (D.turn x).flag) (D.tested x))
    (body : ∀ x y, D.Live x → D.Move x y → Exec p point.body (D.tested x) (D.store y))
    (live : D.Live z) (history : D.Prefix γ start z) :
    ∃ last, D.Finished γ point start last (D.answer z) ∧
      (D.tested last).blocks.size = (D.store z).blocks.size + D.slots z ∧
      ∀ k vs, To p (.live (loopTest point.test point.body .skip ++ k) vs (D.store z))
        (.live k vs (D.tested last)) := by
  generalize eq : z.rest.length = n
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    have run := test z live
    cases flag : (D.turn z).flag with
    | false =>
      rw [flag] at run
      have stopped := laws.stop (z := z) (v := D.tested z) ⟨live,flag,rfl⟩
      exact ⟨z,⟨stopped,history,rfl⟩,stopped.paid,
        fun _ _ => (run _ _).trans (To.choose (b := false) rfl)⟩
    | true =>
      rw [flag] at run
      obtain ⟨t,w,both⟩ := laws.continueFrom (z := z) (v := D.tested z) ⟨live,flag,rfl⟩
      have out : w = D.store t := both.charge.seen.change.2
      subst w
      have move := body z t live both.ownership.seen.change.1
      obtain ⟨last,finished,paid,path⟩ := ih t.rest.length (eq ▸ both.descent)
        both.remaining (history.advance both) rfl
      refine ⟨last,both.stable ▸ finished,paid.trans both.charge.balance,?_⟩
      intro k vs
      refine (run _ _).trans ((To.choose (b := true) rfl).trans ?_)
      refine (move (.again point.test point.body .skip :: k) vs).trans ?_
      refine To.step (u := .live (.exec .skip :: loopTest point.test point.body .skip ++ k) vs
        (D.store t)) rfl rfl ?_
      exact (Exec.skip _ _).trans (path k vs)

/-- The sole call in the destructor uses a nonvirtual receiver check. Its
    own loop is call-free. Its final indexed update is over the actual
    enclosing activation, with the empty container still owned. -/
theorem nested (link : Header.Linked library p) (h : Ready m s xs .destroying)
    (g : Guarded m) (space : m.blocks.size + 1 + xs.length ≤ 2^31)
    (phase : dispatchPhase m (.loc s.loc) k = .loc s.loc) :
    (∀ i : Info, To p (.live (.invoke i clearName [0] :: k) (.ptr s.loc :: vs) m)
      (.live k (.unit :: vs) (cleared m s xs))) ∧
    (heap γ m ∗ representation γ s xs ⊢ |==>
      (heap γ (cleared m s xs) ∗ representation γ s [])) := by
  let D := JointDrain.model γ m s xs .destroying
  let point := JointDrain.site link
  have laws : D.Laws γ point := JointDrain.laws link (.inr rfl)
  have init : D.Live (JointDrain.first m xs) := JointDrain.start h g space
  have test : ∀ z, D.Live z →
      Eval p point.test (D.store z) (boolean (D.turn z).flag) (D.tested z) := by
    rintro ⟨u,ys,j⟩ live
    have ready : Ready u.val s ys .destroying := live.owns.1
    have frame := exposed ready j
    have cur := frame.inside ready (.inr rfl)
    have plain : Eval p JointDrain.condition (shell u.val s j)
        (boolean (!ys.isEmpty)) (shell u.val s j) := by
      apply NullTest.nonempty (base (frame.ready ready).chain) (frame.guard live.owns.2) rfl
        (fun _ _ => rfl)
      · exact (receiver cur).read cur.head (by intro eq; cases eq)
      · exact Eval.cast Eval.lit (by decide) rfl
    cases ys <;> exact plain
  have step : ∀ z t, D.Live z → D.Move z t → Exec p point.body (D.tested z) (D.store t) := by
    intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl⟩ := JointDrain.shape move
    have room : (shell u.val s j).blocks.size + D.cost u (n::ys) ≤ 2^31 := live.room
    simp only [D,shell,enter_size,padded_size,frame_size,Method.Arg.cost,
      JointDrain.cost,List.length_cons] at room
    exact clear_step (p := p) (holes := j) (m := u.val) (s := s) (n := n) (xs := ys)
      (phase := .destroying) live.owns.1 (.inr rfl) (by omega)
  obtain ⟨last,finished,paid,run⟩ := walk laws test step init JointLoop.Model.Prefix.initial
  have done := laws.cleanup init finished paid
  have empty := JointDrain.exhausted done.stopped
  have final : drain last.state.val s last.rest = drain m s xs := done.result
  rw [empty,drain] at final
  have count : D.finalCount last = xs.length + 1 := by
    rw [done.count]
    change 1 + (0 + (JointDrain.model γ m s xs .destroying).cost ⟨m,rfl⟩ xs) = _
    rw [JointDrain.cost,Nat.zero_add,Nat.add_comm]
  constructor
  · have endStore : D.tested last = shell (drain m s xs) s xs.length := by
      have spent : last.paid + last.rest.length = xs.length := finished.stop.seen.holds.1.1
      rw [empty,List.length_nil,Nat.add_zero] at spent
      unfold JointLoop.Model.tested
      simp only [JointLoop.Model.turn,empty,JointLoop.Decision.fee]
      change shell last.state.val s last.paid = _
      rw [spent,final]
    rw [endStore] at run
    intro i
    apply Definition.voidMethod (d := JointDrain.clearDecl.link link)
      rfl rfl (show clearName ≠ "main" by decide) (callable h (.inr rfl)) phase (by omega) rfl
    apply Flow.one
    intro k vs
    exact To.step rfl rfl (run k vs)
  · have restore : heap γ m ∗ representation γ s xs ⊢ |==>
        (heap γ (D.returned last) ∗ representation γ s last.rest) := by
      change heap γ (D.publicStore (JointDrain.first m xs)) ∗ D.owns (JointDrain.first m xs) ⊢ |==>
        (heap γ (D.returned last) ∗ D.owns last)
      iintro H
      imod finished.history.update $$ H with H
      imodintro
      iapply finished.stop.frame $$ H
    rw [JointLoop.Model.returned,count] at restore
    change heap γ m ∗ representation γ s xs ⊢ |==>
      (heap γ (Method.padded last.state.val (xs.length+1)) ∗ representation γ s last.rest) at restore
    rw [empty,final] at restore
    exact restore

/-- Move from live to destroying while the heap still contains every
    node. The header changes phase and its allocation remains owned. -/
theorem beginPhase (h : Ready m s xs) :
    heap γ m ∗ representation γ s xs ⊢ |==>
      (heap γ (during m s) ∗ representation γ s xs) := by
  have active := Destructor.ready h
  have same : ∀ j, j < m.blocks.size → ¬footprint s xs j →
      (during m s).blocks[j]? = m.blocks[j]? := by
    intro j _ away
    have ne : s.root ≠ j := by
      rintro rfl
      exact away (.inl (by simp [Site.owns]))
    simp [during,OneField.ending,OneField.replace,single,ne]
  have enter := heap.exchange (γ := γ) (resources.covers h.layout)
    (resources.unique.mpr ⟨active.sep,active.distinct⟩) (fun _ _ mem => resources.valid active mem)
    (fun _ mem => .inl (resources.member mem)) same active.runtime
  rw [representation.tickets_iff.to_eq]
  exact enter

/-- Both keys of the outer destructor's implicit pointer. No ticket for
    this live parameter may disappear merely because the loop is done. -/
def parameter (n : Nat) (s : Site) : Batch :=
  [(ownerKey n,.owner .auto (.ptr ty) 1),
   (cellKey ⟨n,0⟩,.cell 0 (.ptr ty) .live (.ptr s.loc))]

theorem acquire (h : Ready m s xs .destroying) :
    heap γ m ⊢ |==> (heap γ (Method.body cls s.loc .none m) ∗
      tickets γ (parameter m.blocks.size s)) := by
  have env := (Environment.frame (arg := .none) h trivial).enter
  have valid : ∀ k e, (k,e) ∈ parameter m.blocks.size s →
      Valid (Method.body cls s.loc .none m) k e := by
    intro k e mem
    simp only [parameter,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq <;> cases eq
    · exact .allocation (j := m.blocks.size) (b := Method.self cls s.loc)
        ⟨env.self.nz,env.self.present,rfl,rfl,rfl⟩
    · exact .element env.self
  have fresh : ∀ k ∈ (parameter m.blocks.size s).map Prod.fst, False ∨ m.blocks.size ≤ k.1 := by
    intro k mem
    simp only [parameter,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact .inr (Nat.le_refl _)
  have update := heap.exchange (γ := γ) (m := m) (xs := []) (W := fun _ => False)
    (fun _ _ _ bad => bad.elim) (by simp [parameter,ownerKey,cellKey]) valid fresh
    (fun j lt _ => env.prior j lt) env.self.runtime
  exact sep_emp.mpr.trans update

/-- The pending receiver occupies the only changed block. The slots
    appended by clear are already tombstones, and stay at their indices. -/
theorem release (h : Ready m s [] .destroying) (n : Nat) :
    heap γ (Method.padded (Method.body cls s.loc .none m) n) ∗
      tickets γ (parameter m.blocks.size s) ⊢ |==> heap γ (Method.padded m (n+1)) := by
  let inner := Method.body cls s.loc .none m
  have env : Environment m inner s := (Environment.frame (arg := .none) h trivial).enter
  have width : inner.blocks.size = m.blocks.size + 1 := by
    simp [inner,Method.body,Method.Arg.cost]
  have self := (env.pad n).self
  have covers : Covers (Method.padded inner n) (parameter m.blocks.size s)
      (fun j => j = m.blocks.size) := by
    intro k e ok atThis
    simp only [parameter,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    exact ok.single atThis self.present rfl
  have same : ∀ j, j < (Method.padded inner n).blocks.size → ¬j = m.blocks.size →
      (Method.padded m (n+1)).blocks[j]? = (Method.padded inner n).blocks[j]? := by
    intro j lt away
    by_cases old : j < m.blocks.size
    · exact (Object.holes_at old _).trans ((env.pad n).prior j old).symm
    have before := (Changes.holes inner n (fun _ => False)).retired j (by omega) lt
    have after := (Changes.holes m (n+1) (fun _ => False)).retired j (by omega)
      (by simp only [Method.padded_size,Object.holes_size] at *; omega)
    exact after.trans before.symm
  have update := heap.exchange (γ := γ) (ys := []) covers (by simp)
    (by simp) (by simp) same h.runtime
  iintro H
  imod update $$ H with ⟨W,-⟩
  imodintro
  iexact W

/-- Only the two container blocks remain owed at member cleanup. -/
theorem retireEmpty (h : Ready (after m s xs) s [] .destroying)
    (runtime : (out m s xs).constantFloor = none) :
    heap γ (after m s xs) ∗ representation γ s [] ⊢ |==> heap γ (out m s xs) := by
  have same : ∀ j, j < (after m s xs).blocks.size → ¬footprint s [] j →
      (out m s xs).blocks[j]? = (after m s xs).blocks[j]? := by
    intro j _ away
    have ne : ¬s.owns j := fun own => away (.inl own)
    unfold Site.owns at ne
    have root : s.root ≠ j := by omega
    have field : s.root+1 ≠ j := by omega
    simp [out,OneField.retired,OneField.replace,single,root,field]
  have update := heap.exchange (γ := γ) (ys := []) (resources.covers h.layout) (by simp)
    (by simp) (by simp) same runtime
  iintro ⟨W,R⟩
  ihave T := representation.tickets_iff.1 $$ R
  imod update $$ [$W $T] with ⟨W,-⟩
  imodintro
  iexact W

/-- The inner invocation and both ownership projections come from one
    call of `nested`. Arbitrary pending caller code survives the member
    cleanup and the original entry word remains observable. -/
theorem finish (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live k vs (out m s xs)) [.entered ⟨s.loc,0,dtorName⟩] ∧
    Destroyed s xs m (out m s xs) ∧ Guarded (out m s xs) ∧
    (heap γ m ∗ representation γ s xs ⊢ |==> heap γ (out m s xs)) := by
  have active := Destructor.ready h
  have env := (Environment.frame (arg := .none) active trivial).enter
  have obs := env.inside active (.inr rfl)
  have bound : (Method.body cls s.loc .none (during m s)).blocks.size + 1 + xs.length ≤ 2^31 := by
    simpa [Method.body,Method.Arg.cost,Nat.add_assoc] using space
  obtain ⟨run,update⟩ := nested (γ := γ) (vs := vs) (k := reclaimTail (single s) dtorName k)
    link (env.ready active) (env.guard (Destructor.guarded h g)) bound (destructorPhase obs.active)
  unfold cleared at run update
  erw [framedDrain active] at run update
  have call : Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s xs))
      [.entered ⟨s.loc,0,dtorName⟩] := by
    apply Definition.finalCall (d := endDecl.link link) (s := single s)
      rfl rfl (show dtorName ≠ "main" by decide) h.nz h.header h.runtime (by omega)
    · exact Object.addressOf (receiver obs).stableSelf.plain obs.active.address
    exact run _
  have current : Ready (after m s xs) s [] .destroying :=
    active.drain.transport (fun _ own => Object.holes_at (active.drain.layout.owned own) _) active.drain.runtime
  obtain ⟨dead,valid⟩ := Destructor.effects h g
  refine ⟨call.trans ?_,dead,valid,?_⟩
  · exact (OneField.teardown (s := single s) (t := ptrTy) (v := .ptr .null)
      (Nat.lt_succ_self _) current.header current.field.present rfl).trans (Segment.one rfl rfl)
  · have close := release (γ := γ) active.drain (xs.length+1)
    rw [drain.size] at close
    have retire := retireEmpty (γ := γ) current dead.runtime
    unfold after at retire
    iintro H
    imod beginPhase h $$ H with ⟨W,R⟩
    imod acquire active $$ W with ⟨W,T⟩
    imod update $$ [$W $R] with ⟨W,R⟩
    imod close $$ [$W $T] with W
    iapply retire $$ [$W $R]

/-- Original IntList public destructor contract, including arbitrary
    caller code, frame, exact spent slots, trace and storage disposition. -/
theorem destroy (linked : Header.Linked library p) : Destroy p concrete := by
  intro γ m s xs k vs live space
  dsimp only [concrete] at live ⊢
  apply Rule.inspect (representation.ready live.1)
  intro ready
  obtain ⟨path,retired,guard,change⟩ := finish (γ := γ) (k := k) (vs := vs)
    linked ready live.2.1 space
  apply Rule.lift (exit := .fall) path
  iintro H
  imod change $$ H with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,retired,guard⟩

#print axioms walk
#print axioms nested
#print axioms beginPhase
#print axioms acquire
#print axioms release
#print axioms retireEmpty
#print axioms finish
#print axioms destroy

end Theseus.Tests.JointDestructor
