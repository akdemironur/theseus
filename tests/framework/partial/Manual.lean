import tests.framework.partial.Separate

/-! Use the launch Plan.run interface on the three open operation
    targets. Carry a path explicitly in the invariant. Both numerical
    and separation premises come from the handwritten applications. -/
noncomputable section
namespace Theseus.Tests.Manual
open Framework Framework.VC Framework.JointLoop Framework.SeparateLoop
open Logic Logic.Indexed Library Iris
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ α β : Type} {D : Model σ α β} {a z t : Cursor σ α}
    {p : Program} {site : JointLoop.Site p} {γ : GName} {u v w : Memory}

/-- The selected loop statement enters the guard by one silent step.
    Plan.run includes this step. The common invocation adapter starts
    immediately after it. Preserve the exact continuation and word. -/
theorem enterTest {test : Expr} {body : Stmt} {k : Code} {vs : Stack}
    (path : To p (.live (.exec (.loop test body .skip true) :: k) vs u) (.live k vs v)) :
    To p (.live (loopTest test body .skip ++ k) vs u) (.live k vs v) := by
  have next : Step p .all (.live (.exec (.loop test body .skip true) :: k) vs u)
      (.live (loopTest test body .skip ++ k) vs u) := by
    apply CoreLife.mem_outgoing.mp
    exact List.Mem.head _
  have diff : State.live (.exec (.loop test body .skip true) :: k) vs u ≠ .live k vs v := by
    intro h
    have bad := congrArg List.length (State.live.inj h).1
    simp at bad
  unfold To at path
  generalize State.live k vs v = target at path diff ⊢
  generalize eq : ([] : Word) = word at path
  cases path with
  | refl => exact (diff rfl).elim
  | next _ rest =>
    have empty := (List.append_eq_nil_iff.mp eq.symm).2
    have tail := rest _ next
    rw [empty] at tail
    exact tail

def manual (D : Model σ α β) (a : Cursor σ α) : Plan (Cursor σ α) β where
  valid z m := (D.inv z ∧ m = D.store z) ∧ Path D a z
  footprint z _ := D.ready z.state z.rest
  rank z := z.rest.length
  slots z := D.cost z.state z.rest
  value z := D.value z.state z.rest
  tested z _ b m := (D.turn z).flag = b ∧ m = D.tested z
  move z _ _ t m := D.Move z t ∧ m = D.store t

theorem live (h : (manual D a).Live z u) : D.plan.Live z u :=
  ⟨h.holds.1,h.owns,h.room⟩

theorem primitive (h : (manual D a).Advanced z u v t w) : D.plan.Advanced z u v t w :=
  ⟨⟨live h.toLive,h.checked⟩,h.change⟩

theorem localLive (h : (manual D a).Live z u) : D.Live z := by
  have eq : u = D.store z := h.holds.1.2
  subst u
  exact live h

def Result (D : Model σ α β) (γ : GName) (site : JointLoop.Site p)
    (a : Cursor σ α) (value : β) (v : Memory) :=
  ∃ z, D.Finished γ site a z value ∧ v = D.tested z

theorem run (lo : D.Laws γ site) (prices : Costs D) (ownership : Resources D γ) :
    Run D γ site := by
  constructor
  intro start k vs init ordinary
  have result : Traversal p (.loop site.test site.body .skip true) (D.store start) k vs
      (D.answer start) (D.slots start) (Result D γ site start)
      (fun _ v => ∃ z, v = D.tested z ∧ Restored D γ z (D.store z) v) := by
    refine Plan.run site.pos (manual D start) start site.anchor ordinary
      ⟨init.holds,.nil⟩ init.owns rfl rfl init.room ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro z u active
      have eq : u = D.store z := active.holds.1.2
      subst u
      exact ⟨_,_,⟨rfl,rfl⟩,lo.guard z (live active)⟩
    · intro z u v seen
      have eq : v = D.tested z := seen.checked.2
      subst v
      obtain ⟨t,move⟩ := D.enabled seen.checked.1
      exact ⟨_,_,lo.body z t (localLive seen.toLive) move,move,rfl⟩
    · intro z u v t w edge
      exact ⟨⟨lo.inv z t (localLive edge.toLive) edge.change.1,edge.change.2⟩,
        edge.holds.2.snoc (primitive edge)⟩
    · intro z u v t w edge
      exact lo.support z t (localLive edge.toLive) edge.change.1
    · intro z u v t w edge
      have move : D.Move z t := edge.change.1
      cases move
      exact Nat.lt_succ_self _
    · intro z u v t w edge
      exact lo.answer z t (localLive edge.toLive) edge.change.1
    · intro z u v t w edge
      exact prices.balance (primitive edge)
    · intro z u v no
      have hu : u = D.store z := no.holds.1.2
      have hv : v = D.tested z := no.checked.2
      subst u v
      have seen : D.plan.Seen z (D.store z) false (D.tested z) := ⟨live no.toLive,no.checked⟩
      have checked := lo.guard z seen.toLive
      rw [show (D.turn z).flag = false from no.checked.1] at checked
      have restore := ownership.restore seen
      exact ⟨z,⟨⟨seen,checked,prices.terminal seen,restore.old,restore.retire,restore.frame⟩,
        ownership.history no.holds.2,rfl⟩,rfl⟩
    · intro z u v no
      have eq : u = D.store z := no.holds.1.2
      subst u
      exact ⟨z,no.checked.2,ownership.restore ⟨live no.toLive,no.checked⟩⟩
    · intro z u v no
      exact prices.terminal ⟨live no.toLive,no.checked⟩
  obtain ⟨out,⟨z,done,rfl⟩,_,paid,_,path⟩ := result
  exact ⟨z,done,paid,enterTest path⟩

theorem scan : Separate.Scan.Target p := by
  apply Separate.Scan.realize
  intro window m frame name ops assertion link
  exact run (JointSearch.laws ops assertion link) (Separate.Scan.byHandCost ops assertion)
    (Separate.Scan.byHandOwn ops assertion)

theorem clear (link : Header.Linked IntList.library p) : Applications.Nodes.Offers p .clear := by
  apply Separate.Drain.realize link
  intro name m receiver xs
  exact run (JointDrain.laws link (.inl rfl)) Separate.Drain.byHandCost Separate.Drain.byHandOwn

theorem untilKey : Separate.Partial.Target := by
  apply Separate.Partial.realize
  intro name m receiver xs ref key
  exact run JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn

open JointPartial.Witness in
theorem three (γ : GName) :
    Whole γ (populated 7) input 7 6 [JointPartial.Witness.z] ∧ Whole γ (populated 9) input 9 8 [] ∧
      Whole γ vacant [] 7 2 [] :=
  ⟨Separate.Cases.whole (filled 7) γ
      (run JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn),
    Separate.Cases.whole (filled 9) γ
      (run JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn),
    Separate.Cases.whole empty γ
      (run JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn)⟩

#print axioms enterTest
#print axioms run
#print axioms scan
#print axioms clear
#print axioms untilKey
#print axioms three

open Lean

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``JointSearch.invoke,``JointDrain.clear,``JointPartial.drainUntil,
    ``Model.Laws.rule,``Model.Laws.atTest,``Model.Laws.advance,``Model.Laws.stop,``Model.Prefix.advance,
    ``inferResources,``inferCosts,``combine,``Costs.execute,``Separate.Cases.three,
    ``JointPartial.Witness.Initial.whole,``JointPartial.Witness.Initial.invoke]
  let required := [``Plan.run,``manual,``run,``enterTest,``Resources.history]
  for (root,family,law) in [(``scan,`Theseus.Tests.Separate.Scan,``JointSearch.laws),
                             (``clear,`Theseus.Tests.Separate.Drain,``JointDrain.laws),
                             (``untilKey,`Theseus.Tests.Separate.Partial,``JointPartial.laws)] do
    checkPass env [root] (blocked ++ [`Theseus.Tests.JointPartial.Witness, family ++ `independent,
      family ++ `handCost, family ++ `handOwnership])
      ([law, family ++ `byHandCost, family ++ `byHandOwn, family ++ `realize, ``Run.rule] ++ required)
  checkPass env [``three] blocked ([``Separate.Cases.whole,``Separate.Partial.byHandCost,
    ``Separate.Partial.byHandOwn,``JointPartial.endpoint,``JointPartial.leave] ++ required)

end Theseus.Tests.Manual
