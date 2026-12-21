import RenewLink
import RenewRecover
import Theseus.Library.Execution

namespace Theseus.Tests.Renew
open Logic Logic.Indexed Framework Framework.LifetimeComposition Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192

/-- The native reachability witness is independent of either contract. -/
theorem witness : OutcomeOf program (.normal 48) :=
  Library.Execution.witness 72 (by decide +kernel)

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 48 :=
  ⟨verified.only,fun h => h.symm ▸ witness⟩

theorem nativeWord {w : Word} {o : Outcome}
    (path : RollbackTrace.Walk program .all (initial program) w (.final o)) :
    o = .normal 48 ∧ w = [] ∧ after.liveScalar? "d0" = some (x,1) ∧
    after.blocks[2]? = atCall.blocks[2]? := by
  obtain ⟨rfl,rfl,publication⟩ := composedResult.walk path
  exact ⟨rfl,rfl,publication.generation,publication.frame.other 2 (by decide)⟩

theorem sameValueNewLifetime (γ : GName) :
    atCall.load (.loc x) = after.load (.loc x) ∧
    atCall.liveScalar? "d0" = some (x,0) ∧ after.liveScalar? "d0" = some (x,1) ∧
    gap.address (.loc x) = .ok (.ptr x) ∧ gap.load (.loc x) ≠ .ok (.num 41) ∧
    iprop(heap γ after ∗ integer γ x 0 41 ⊢ False) := by
  have pub := (fragment γ [] []).2
  exact ⟨rfl,rfl,pub.generation,rfl,(by intro bad; cases bad),pub.stale⟩

theorem retiredOwner (γ : GName) {j : Nat} (which : j = 1 ∨ j = 2) :
    heap γ reclaimed ∗ owner γ j .auto .int 1 ⊢ False := by
  refine owner_agreement.trans ?_
  iintro %fact
  obtain ⟨_,active⟩ := fact
  have present := active.present
  rcases which with rfl | rfl <;> cases present

namespace Failure

/-- Real progress through the scan, cancellation and handler entry, for
    either suffix. No fixed-run witness is used for this universal cut. -/
theorem caught (again : Bool) : To (source again) (initial (source again))
    (.live (.eval (result again) :: returnCode) [] handling) := by
  have h := Cancel.cut (γ := 0) (p := source again) (vs := [.loc n]) abort (scan again)
  exact (first again).trans (h.path.trans (toCatch again))

theorem retained :
    ended.blocks[1]? = some (some dead) ∧ dead.phase = .ended ∧ dead.generation = 1 ∧
    ended.address (.loc x) = .ok (.ptr x) ∧ ended.liveScalar? "x" = none ∧
    ended.load (.loc x) ≠ .ok (.num 7) ∧ ended.write (.loc x) (.num 7) ≠ .ok atThrow ∧
    ended.load ex.loc = .ok (.num 34) ∧ ended.load (.loc saved) = .ok (.num 7) ∧
    ended.load (.loc n) = .ok (.num 1) ∧ published.liveScalar? "x" = some (x,2) := by
  obtain ⟨absent,address,load,store⟩ := Memory.cancelPlacement_gap abort (.num 7)
  exact ⟨rfl,rfl,rfl,address,absent,(by rw [load]; intro h; cases h),
    (by rw [store]; intro h; cases h),rfl,rfl,rfl,rfl⟩

theorem noRollback :
    ¬ Renewal.Published atThrow ended "x" x 0 (.num 7) ∧
    ended.load (.loc n) ≠ .ok (.num 0) := by
  obtain ⟨_,_,_,_,absent,_,_,_,_,incremented,_⟩ := retained
  exact ⟨(fun h => by cases absent.symm.trans h.generation),
    fun bad => by cases incremented.symm.trans bad⟩

theorem badPath : To (source false) (initial (source false))
    (.final (.fault (.ub "example: object outside its lifetime"))) :=
  (caught false).trans staleRead

theorem noStaleRead (P : Int → Prop) (T : String → Prop) : ¬ VerifiedMain (source false) P T :=
  fun h => h.outcome ⟨_,(LifetimeComposition.progress badPath).reaches,.done⟩

theorem retryPath : To (source true) (initial (source true)) (.final (.normal 42)) :=
  (caught true).trans (retried.trans (released.trans (Arguments.mainReturn rfl)))

theorem exactRetry (o : Outcome) : OutcomeOf (source true) o ↔ o = .normal 42 :=
  ⟨verified.only,fun eq => eq.symm ▸ ⟨_,(LifetimeComposition.progress retryPath).reaches,.done⟩⟩

theorem wrongHistory {w : Word} (nonempty : w ≠ []) :
    ¬ RollbackTrace.Walk (source true) .all (initial (source true)) w (.final (.normal 42)) := by
  intro path
  obtain ⟨_,_,rfl,last⟩ := retryPath.factor path
  cases last with
  | refl => exact nonempty rfl
  | cons impossible _ => cases impossible

end Failure

#print axioms witness
#print axioms exactResult
#print axioms nativeWord
#print axioms sameValueNewLifetime
#print axioms retiredOwner
#print axioms Failure.caught
#print axioms Failure.retained
#print axioms Failure.noRollback
#print axioms Failure.badPath
#print axioms Failure.noStaleRead
#print axioms Failure.retryPath
#print axioms Failure.exactRetry
#print axioms Failure.wrongHistory
end Theseus.Tests.Renew
