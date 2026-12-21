import tests.framework.KernelDeps
import Theseus.Framework.SeparateLoop
import tests.framework.JointLoop
import tests.framework.partial.Witness

/-! Run the same three open operations with separate derivations.
    Each disabled pass receives a handwritten replacement. The only
    common assembly code after the passes is the checked driver and
    the public operation adapter. -/
noncomputable section
namespace Theseus.Tests.Separate
open Framework Framework.VC Framework.SeparateLoop Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {γ : GName} {p : Program} {m : Memory} {k : Code} {vs : Stack}

/-- A manual proof of terminal ownership for a specified padded
    activation. The caller supplies the old-block projection. -/
private theorem manualStop {σ α β} {M : JointLoop.Model σ α β}
    {z : JointLoop.Cursor σ α} {u v : Memory} (seen : M.plan.Seen z u false v)
    (runtime : (M.publicStore z).constantFloor = none)
    (prior : ∀ j, j < M.extent → (M.store z).blocks[j]? = (M.publicStore z).blocks[j]?) :
    Restored M γ z u v := by
  have hu : u = M.store z := seen.holds.2
  have hv : v = M.tested z := seen.checked.2
  subst u v
  refine ⟨?_,(Changes.holes (M.store z) (M.turn z).fee M.writes).retired,?_⟩
  · intro j lt
    have ok : j < (M.store z).blocks.size := by rw [M.storeSize]; omega
    exact (Object.holes_at ok (M.turn z).fee).trans (prior j lt)
  · apply sep_mono_left
    apply heap.transport (out := M.returned z) _ runtime
    intro j b live
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp live).choose (M.finalCount z)).trans live

namespace Scan
open Library.Search Applications.Seek JointSearch
variable {w : Window D} {F : Nat → Memory} {xs : List Int}
  (ops : Operations p w locs .object m F) (P : Assertion)

theorem byHandCost : Costs (model ops P) := by
  constructor
  · intro z u v t r edge
    have hu : u = (model ops P).store z := edge.holds.2
    have hr : r = (model ops P).store t := edge.change.2
    obtain ⟨i,x,ys,j,rfl,rfl,miss⟩ := shape ops P edge.change.1
    rw [hu,hr,JointLoop.Model.storeSize,JointLoop.Model.storeSize]
    simp only [JointLoop.Model.slots,agrees,tests,miss,↓reduceIte]
    omega
  · rintro ⟨i,ys,j⟩ u v seen
    have hu : u = (model ops P).store ⟨i,ys,j⟩ := seen.holds.2
    have hv : v = (model ops P).tested ⟨i,ys,j⟩ := seen.checked.2
    have no : ((model ops P).turn ⟨i,ys,j⟩).flag = false := seen.checked.1
    rw [hu,hv,JointLoop.Model.tested,Method.padded_size,JointLoop.Model.slots,agrees]
    cases ys with
    | nil => rfl
    | cons x ys =>
      by_cases hit : x = w.key
      · simp [JointLoop.Model.turn,model,JointLoop.Decision.fee,hit,tests]
      · simp [JointLoop.Model.turn,model,JointLoop.Decision.flag,hit] at no

private theorem project (z : Mark) (j : Nat) (lt : j < m.blocks.size) :
    ((model ops P).store z).blocks[j]? = m.blocks[j]? := by
  have ok : j < (F z.state).blocks.size := by rw [ops.size]; omega
  exact (Object.holes_at ok z.paid).trans (ops.prior _ _ lt)

theorem byHandOwn : Resources (model ops P) γ := by
  constructor
  · intro z u v t r edge
    have hv : v = (model ops P).tested z := edge.checked.2
    have hr : r = (model ops P).store t := edge.change.2
    subst v r
    refine ⟨edge,⟨rfl,?_,fun _ _ _ impossible => impossible.elim,fun _ h => h,
      fun _ _ _ _ => rfl,fun _ _ => rfl⟩,?_,project ops P t⟩
    · change heap γ m ∗ P ⊢ |==> (heap γ m ∗ P)
      iintro H
      imodintro
      iexact H
    · intro j lt
      have ok : j < ((model ops P).store z).blocks.size := by
        rw [JointLoop.Model.storeSize]
        omega
      exact (Object.holes_at ok _).trans (project ops P z j lt)
  · intro z u v seen
    have h : Suffix w m z.state z.rest := seen.owns
    exact manualStop seen h.data.runtime (project ops P z)

end Scan

namespace Drain
open Library.IntList Applications.Nodes JointDrain
variable {s : Site} {xs : List Node} {phase : Phase}

theorem byHandCost : Costs (model γ m s xs phase) := by
  constructor
  · intro z u v t r edge
    have hu : u = (model γ m s xs phase).store z := edge.holds.2
    have hr : r = (model γ m s xs phase).store t := edge.change.2
    obtain ⟨q,n,ys,j,rfl,rfl⟩ := shape edge.change.1
    rw [hu,hr,JointLoop.Model.storeSize,JointLoop.Model.storeSize]
    simp only [JointLoop.Model.slots,cost,List.length_cons]
    omega
  · intro z u v seen
    have hu : u = (model γ m s xs phase).store z := seen.holds.2
    have hv : v = (model γ m s xs phase).tested z := seen.checked.2
    have no : ((model γ m s xs phase).turn z).flag = false := seen.checked.1
    rw [hu,hv,JointLoop.Model.tested,Method.padded_size,JointLoop.Model.slots,cost]
    rw [JointLoop.Model.turn,JointDrain.exhausted no]
    rfl

theorem byHandOwn : Resources (model γ m s xs phase) γ := by
  constructor
  · intro z u v t r edge
    have hv : v = (model γ m s xs phase).tested z := edge.checked.2
    have hr : r = (model γ m s xs phase).store t := edge.change.2
    subst v r
    obtain ⟨q,n,ys,j,rfl,rfl⟩ := shape edge.change.1
    have h : Ready q.val s (n::ys) phase := edge.owns.1
    refine ⟨edge,exchange h edge.holds.1.2.2,?_,?_⟩
    · intro i lt
      exact (exposed h j).prior i (by rw [q.property]; exact lt)
    · intro i lt
      exact (exposed h.detach (j+1)).prior i (by rw [detach.size,q.property]; exact lt)
  · intro z u v seen
    have h : Ready z.state.val s z.rest phase := seen.owns.1
    apply manualStop seen h.runtime
    intro i lt
    exact (exposed h z.paid).prior i (by rw [z.state.property]; exact lt)

end Drain

namespace Partial
open Library.IntList JointPartial
variable {s : Site} {xs : List Node} {a : Addr} {key : Int}

theorem byHandCost : Costs (model γ m s xs a key) := by
  constructor
  · intro z u v t r edge
    have hu : u = (model γ m s xs a key).store z := edge.holds.2
    have hr : r = (model γ m s xs a key).store t := edge.change.2
    obtain ⟨q,n,ys,j,rfl,rfl,miss⟩ := shape edge.change.1
    rw [hu,hr,JointLoop.Model.storeSize,JointLoop.Model.storeSize]
    simp only [JointLoop.Model.slots,cost,consumed,ite_eq_right miss,List.length_cons]
    omega
  · intro z u v seen
    have hu : u = (model γ m s xs a key).store z := seen.holds.2
    have hv : v = (model γ m s xs a key).tested z := seen.checked.2
    have no : ((model γ m s xs a key).turn z).flag = false := seen.checked.1
    rw [hu,hv,JointLoop.Model.tested,fee,Method.padded_size,JointLoop.Model.slots,cost]
    rw [flag] at no
    cases rem : z.rest with
    | nil => rfl
    | cons n ys =>
      rw [rem] at no
      have hit : key = n.value := by simpa [keepGoing] using no
      simp [consumed,hit]

theorem byHandOwn : Resources (model γ m s xs a key) γ := by
  constructor
  · intro z u v t r edge
    have hv : v = (model γ m s xs a key).tested z := edge.checked.2
    have hr : r = (model γ m s xs a key).store t := edge.change.2
    subst v r
    obtain ⟨q,n,ys,j,rfl,rfl,_⟩ := shape edge.change.1
    have h : Ready q.val s (n::ys) := edge.owns.1
    have ch := JointDrain.exchange (u := q) (γ := γ) (xs := xs) (j := j) h edge.holds.1.1
    refine ⟨edge,⟨ch.scopes,ch.update,ch.gone,ch.staysDead,ch.kept,ch.outside⟩,?_,?_⟩
    · intro i lt
      rw [JointLoop.Model.tested,fee]
      exact ((env (a := a) h j).pad 1).prior i (by rw [q.property]; exact lt)
    · intro i lt
      exact (env (a := a) h.detach (j+1+1)).prior i (by rw [detach.size,q.property]; exact lt)
  · intro z u v seen
    have h : Ready z.state.val s z.rest := seen.owns.1
    apply manualStop seen h.runtime
    intro i lt
    exact (env (a := a) h z.paid).prior i (by rw [z.state.property]; exact lt)

end Partial

namespace Scan
open Library.Search Applications.Seek JointSearch

def Target (p : Program) :=
  ∀ {w : Window D} {xs : List Int} {m : Memory} {k : Code} {vs : Stack} {γ : GName}
    (_ : Header.Linked library p) (_ : Inputs w m)
    (_ : w.first + xs.length = w.last) (_ : Object.Ordinary k)
    (_ : m.blocks.size + Mode.room .object xs.length ≤ 2^31),
    Invocation γ p (D.fn .object) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (Mode.slots .object w.key xs) (.num (result w xs)) [] (values γ w w.first xs))

theorem realize (run : ∀ {w : Window D} {m F γ}
    (ops : Operations p w locs .object m F) (P : Assertion) (link : Header.Linked library p),
      Run (model ops P) γ (site link)) : Target p := by
  intro w xs m k vs γ link inputs length phase space
  intro info order stack gathered
  apply Rule.inspect (suffix inputs length)
  intro data
  have checked := originalAt (instantiated link .int4)
  have fresh := checked.shape.locals .object
  have room : m.blocks.size + 4 ≤ 2^31 := by
    simp only [Mode.room,Mode.width,Mode.extra] at space
    omega
  let ops := Objects.dictionary checked Selection.int4.layout inputs fresh room
  let P := values γ w w.first xs
  have enter := (launch (i := info) (k := k) inputs fresh (checked.search .object) gathered).trans
    (ops.start k vs)
  have path := (run (γ := γ) ops P link).rule (laws ops P link) (start ops P data space)
    (exit := fun i => .value (.num i)) (tail := tail D locs .object k)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) phase enter
    (leave ops P link)
  apply Rule.consequence path (.rfl)
  intro e out word
  apply exists_elim
  intro z
  apply Take.pureLeft
  rintro ⟨done,rfl,rfl,rfl⟩
  have count : (model ops P).finalCount z = Mode.slots .object w.key xs := by
    rw [done.count]
    change 4 + (0 + (model ops P).cost w.first xs) = _
    rw [Nat.zero_add,agrees ops P w.first xs]
    rfl
  rw [JointLoop.Model.returned,count]
  unfold retained
  exact sep_intro_emp_valid_left (pure_intro ⟨rfl,rfl,rfl⟩) .rfl

theorem independent : Target p := by
  apply realize
  intro w m F γ ops P link
  exact separate (laws ops P link)

theorem handCost : Target p := by
  apply realize
  intro w m F γ ops P link
  have lo := laws (γ := γ) ops P link
  exact combine lo (byHandCost ops P) (inferResources (localFacts lo))

theorem handOwnership : Target p := by
  apply realize
  intro w m F γ ops P link
  exact combine (laws ops P link) (inferCosts _) (byHandOwn ops P)

theorem joint : Target p := by
  intro w xs m k vs γ link inputs length phase space
  exact JointSearch.invoke link inputs length phase space

end Scan

namespace Drain
open Library.IntList Applications.Nodes JointDrain

theorem realize (link : Header.Linked library p)
    (run : ∀ {γ m s xs}, Run (model γ m s xs .live) γ (site link)) : Offers p .clear := by
  intro γ m s xs k vs ordinary live _ room info order args given
  have see : heap γ m ∗ (concrete.own γ s xs ∗ IntList.Action.clear.input γ) ⊢
      ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,P,-⟩
    iapply representation.ready live.1 $$ [$W $P]
  apply Rule.inspect see
  intro ready
  change m.blocks.size + (xs.length+1) ≤ 2^31 at room
  let M := model γ m s xs .live
  have init : M.Live (first m xs) := start ready live.2.1 (by omega)
  have lo : M.Laws γ (site link) := laws link (.inl rfl)
  have launch := enter (info := info) link ready ordinary (by omega) given
  have leaveStep : ∀ z, M.Finished γ (site link) (first m xs) z (M.answer (first m xs)) →
      To p (.live (tail k) vs (M.tested z)) (.live k (.unit::vs) (M.returned z)) := by
    intro z _
    rcases z with ⟨u,ys,j⟩
    cases ys <;> exact leave (u := u.val) (s := s) (j := j)
  have applyRun : Run M γ (site link) := run
  have path := applyRun.rule lo init (tail := tail k) (exit := fun _ => .value .unit)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) ordinary launch leaveStep
  apply Rule.consequence path
  · exact sep_emp.mp
  intro e out word
  apply exists_elim
  intro z
  apply Take.pureLeft
  rintro ⟨done,rfl,rfl,rfl⟩
  have empty := JointDrain.exhausted done.stopped
  have spec := effect ready done
  have after : Ready (M.returned z) s [] := by
    have finalReady : Ready z.state.val s z.rest := done.ready.1
    rw [empty] at finalReady
    exact finalReady.transport
      (fun _ mem => Object.holes_at (finalReady.layout.owned mem) _) finalReady.runtime
  change representation γ s z.rest ⊢
    ⌜Exit.value .unit = .value (IntList.Action.clear.result xs) ∧ ([] : Word) = [] ∧
      concrete.live (M.returned z) s [] ∧ Effect m (M.returned z) s xs .clear⌝ ∗
      representation γ s [] ∗ emp
  rw [empty]
  exact sep_intro_emp_valid_left
    (pure_intro ⟨rfl,rfl,after.live (spec.dead 0 live.2.1),spec⟩) sep_emp.mpr

theorem independent (link : Header.Linked library p) : Offers p .clear := by
  apply realize link
  intro γ m s xs
  exact separate (laws link (.inl rfl))

theorem handCost (link : Header.Linked library p) : Offers p .clear := by
  apply realize link
  intro γ m s xs
  have lo := laws (γ := γ) (m := m) (s := s) (xs := xs) (phase := .live) link (.inl rfl)
  exact combine lo byHandCost (inferResources (localFacts lo))

theorem handOwnership (link : Header.Linked library p) : Offers p .clear := by
  apply realize link
  intro γ m s xs
  exact combine (laws link (.inl rfl)) (inferCosts _) byHandOwn

theorem joint (link : Header.Linked library p) : Offers p .clear := JointDrain.clear link

end Drain

namespace Partial
open Library.IntList JointPartial
open JointDrain (first)

def Target :=
  ∀ {γ : GName} {s : Site} {xs : List Node} {a : Addr} {g : Nat}
    {key : Int} {m : Memory} {k : Code} {vs : Stack}
    (_ : Object.Ordinary k) (_ : concrete.live m s xs) (_ : ¬footprint s xs a.block)
    (_ : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31),
    Invocation γ program drainDecl.key [.ptr s.loc,.loc a] m
      iprop(representation γ s xs ∗ integer γ a g key) k vs (JointPartial.post γ m s xs a g key)

theorem realize (run : ∀ {γ m s xs a key}, Run (model γ m s xs a key) γ site) : Target := by
  intro γ s xs a g key m k vs ordinary live apart room
  intro info order args given
  have see : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢ ⌜Ready m s xs⌝ := by
    iintro ⟨W,P,-⟩
    iapply representation.ready live.1 $$ [$W $P]
  have borrowed : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢
      ⌜∃ b, Slot m a b g .int .live (.num key)⌝ := by
    iintro ⟨W,-,K⟩
    iapply Indexed.agreement $$ [$W $K]
  apply Rule.inspect see
  intro ready
  apply Rule.inspect borrowed
  rintro ⟨b,slot⟩
  let D := model γ m s xs a key
  have init : D.Live (first m xs) := start ready live.2.1 apart slot room
  have lo : D.Laws γ site := laws
  have launch := enter (info := info) ready slot ordinary (by omega) given
  have applyRun : Run D γ site := run
  have path := applyRun.rule lo init (tail := tail k) (exit := fun _ => .value .unit)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) ordinary launch (fun z _ => leave z)
  apply Take.rule path (Take.first (Take.self _) (integer γ a g key))
  intro e out word
  apply Take.existsLeft
  intro z
  refine sep_assoc.mp.trans (Take.pureLeft ?_)
  rintro ⟨done,rfl,rfl,rfl⟩
  obtain ⟨last,spec⟩ := endpoint done
  change representation γ s z.rest ∗ integer γ a g key ⊢ _
  rw [last]
  exact sep_intro_emp_valid_left
    (pure_intro ⟨rfl,rfl,spec.ready.live (spec.dead 0 live.2.1),spec⟩) .rfl

theorem independent : Target := by
  apply realize
  intro γ m s xs a key
  exact separate laws

theorem handCost : Target := by
  apply realize
  intro γ m s xs a key
  exact combine laws byHandCost (inferResources (localFacts laws))

theorem handOwnership : Target := by
  apply realize
  intro γ m s xs a key
  exact combine laws (inferCosts _) byHandOwn

theorem joint : Target := by
  intro γ s xs a g key m k vs ordinary live apart room
  exact drainUntil ordinary live apart room

end Partial


namespace Cases
open Library.IntList JointPartial JointPartial.Witness
open JointDrain (first)
variable {xs : List Node} {key : Int}

/-- The same concrete caller and heap updates as the original trial.
    Only the derivation of the initial loop segment changes. -/
theorem whole (h : Initial m xs key) (γ : GName)
    (proof : Run (model γ m receiver xs ref key) γ site) :
    Whole γ m xs key (2*(consumed key xs).length+2) (suffix key xs) := by
  let D := model γ m receiver xs ref key
  have init : D.Live (first m xs) := start h.ready h.guard h.outside h.keySlot h.room
  have lo : D.Laws γ site := laws
  have ordinary : Object.Ordinary [] := fun _ _ => rfl
  obtain ⟨last,finish,paid,run⟩ := proof.atTest (vs := []) (k := tail []) init ordinary
  obtain ⟨same,spec⟩ := endpoint (lo.cleanup init finish paid)
  refine ⟨D.returned last,spec,spec.size,rfl,
    spec.outside _ (Array.getElem?_eq_some_iff.mp h.frame.present).choose h.disjoint,?_,?_⟩
  · intro info order args given
    have room := h.room
    have begin := enter (info := info) h.ready h.keySlot ordinary (by omega) given
    exact begin.trans (run.trans (leave last))
  · change heap γ m ∗ pre γ xs key ⊢ |==> (heap γ (D.returned last) ∗ pre γ (suffix key xs) key)
    rw [← same]
    dsimp only [Witness.pre]
    iintro ⟨W,R,K,F⟩
    have update : heap γ m ∗ representation γ receiver xs ⊢ |==> (heap γ last.state.val ∗
        representation γ receiver last.rest) := finish.history.update
    have restore : heap γ last.state.val ∗ representation γ receiver last.rest ⊢
        heap γ (D.returned last) ∗ representation γ receiver last.rest := finish.stop.frame
    imod update $$ [$W $R] with H
    ihave ⟨W,R⟩ := restore $$ H
    imodintro
    iframe

theorem three (γ : GName) :
    Whole γ (populated 7) input 7 6 [z] ∧ Whole γ (populated 9) input 9 8 [] ∧
      Whole γ vacant [] 7 2 [] :=
  ⟨whole (filled 7) γ (separate laws),whole (filled 9) γ (separate laws),
    whole empty γ (separate laws)⟩

/-- Omitting either field leaves a typed obligation. Supplying the
    sibling computation twice cannot discharge it. Restore exactly the
    missing field, then check the same concrete cumulative result. -/
theorem withoutCost (γ : GName) : Whole γ (populated 7) input 7 6 [z] := by
  have lo : (model γ (populated 7) receiver input ref 7).Laws γ site := laws
  have own := inferResources (localFacts lo)
  apply whole (filled 7) γ
  fail_if_success (refine combine lo ?_ own); done
  fail_if_success exact combine lo own own
  exact combine lo Partial.byHandCost own

theorem withoutOwnership (γ : GName) : Whole γ (populated 7) input 7 6 [z] := by
  let M := model γ (populated 7) receiver input ref 7
  have lo : M.Laws γ site := laws
  have cost := inferCosts M
  apply whole (filled 7) γ
  fail_if_success (refine combine lo cost ?_); done
  fail_if_success exact combine lo cost cost
  exact combine lo cost Partial.byHandOwn

/-- A false guard on an actual nonempty suffix still requires its
    slot. The restoration proof alone cannot justify a second slot. -/
theorem finalTest (γ : GName) :
    let M := model γ (populated 7) receiver input ref 7
    ∃ last, last.rest = [z] ∧ Restored M γ last (M.store last) (M.tested last) ∧
      (M.tested last).blocks.size = (M.store last).blocks.size + 1 ∧
      (M.tested last).blocks.size ≠ (M.store last).blocks.size + 2 := by
  intro M
  have h := filled 7
  have init : M.Live (first (populated 7) input) := start h.ready h.guard h.outside h.keySlot h.room
  have lo : M.Laws γ site := laws
  obtain ⟨last,done,paid,_⟩ :=
    (separate lo).atTest (vs := []) (k := []) init (fun _ _ => rfl)
  have kept : last.rest = [z] := (endpoint (lo.cleanup init done paid)).1
  have no := done.stop.seen
  have spent := (inferCosts M).terminal no
  have slots : M.slots last = 1 := by
    rw [JointLoop.Model.slots,kept]
    rfl
  rw [slots] at spent
  exact ⟨last,kept,(inferResources (localFacts lo)).restore no,spent,by omega⟩

end Cases

#print axioms inferCosts
#print axioms inferResources
#print axioms separate
#print axioms Scan.independent
#print axioms Scan.handCost
#print axioms Scan.handOwnership
#print axioms Scan.joint
#print axioms Drain.independent
#print axioms Drain.handCost
#print axioms Drain.handOwnership
#print axioms Drain.joint
#print axioms Partial.independent
#print axioms Partial.handCost
#print axioms Partial.handOwnership
#print axioms Partial.joint
#print axioms Cases.three
#print axioms Cases.withoutCost
#print axioms Cases.withoutOwnership
#print axioms Cases.finalTest
end Theseus.Tests.Separate

/- Follow the kernel dependencies using the same traversal as
   scripts/VerifyAudit.lean.in. Shared imports alone do not show that
   either pass is independent. Check required dependencies as well. -/
namespace Theseus.Tests.Separate
open Lean Theseus.Framework Theseus.Framework.SeparateLoop

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``JointLoop.Model.Laws.advance,``JointLoop.Model.Laws.stop,
    ``JointLoop.Model.Laws.atTest,``JointLoop.Model.Laws.rule,
    ``JointLoop.Model.chargeMove,``JointLoop.Model.chargeStop,``JointLoop.Model.Prefix.advance]
  let numeric := [``inferCosts,``budget]
  let spatial := [``inferResources,``localFacts]
  checkPass env [``inferCosts,``Costs.execute]
    (blocked ++ spatial ++ [``Resources.history,``JointLoop.Model.Laws.change])
    [``budget,``budget_eq,``While.account]
  checkPass env [``inferResources,``localFacts,``Resources.history]
    (blocked ++ numeric ++ [``Costs.execute,``Costs.balance,``Costs.terminal])
    [``JointLoop.Model.Laws.change,``JointLoop.Model.Change.update]
  checkPass env [``Scan.independent,``Drain.independent,``Partial.independent,``Cases.three]
    blocked (numeric ++ spatial ++ [``Costs.execute,``Resources.history,``Run.rule])
  checkPass env [``Scan.handCost,``Drain.handCost,``Partial.handCost,``Cases.withoutCost]
    (blocked ++ numeric) (spatial ++ [``Scan.byHandCost,``Drain.byHandCost,``Partial.byHandCost])
  checkPass env [``Scan.handOwnership,``Drain.handOwnership,``Partial.handOwnership,``Cases.withoutOwnership]
    (blocked ++ spatial) (numeric ++ [``Scan.byHandOwn,``Drain.byHandOwn,``Partial.byHandOwn])
  checkPass env [``Scan.joint,``Drain.joint,``Partial.joint] (numeric ++ spatial)
    [``JointLoop.Model.Laws.advance,``JointLoop.Model.Laws.stop,``JointLoop.Model.Laws.atTest]

end Theseus.Tests.Separate
