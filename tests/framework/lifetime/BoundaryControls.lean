import Theseus.RunTrace
import BoundaryApplications
import BoundaryLink
import Theseus.Applications.StopWitness
import Theseus.Applications.RecoverWitness

/-! Reachability enters only for exact results and control refutations. -/
namespace BoundaryReplay.Controls
open Theseus Framework Framework.LifetimeBoundary Logic RollbackTrace
open Applications.Stop Library.Guard

private theorem exactResult {p : Program} {g : LifetimeBoundary.Target} (proof : Check p (initial p) g)
    (witness : OutcomeOf p g.result.outcome) (r : Outcome) :
    OutcomeOf p r ↔ r = g.result.outcome := by
  refine ⟨fun path => ?_,fun eq => eq.symm ▸ witness⟩
  obtain ⟨_,reached,done⟩ := path
  cases done
  obtain ⟨_,run⟩ := reaches_iff.mp reached
  exact (proof.observed run).2

theorem strictExact (r : Outcome) : OutcomeOf strict r ↔ r = .terminated Boundary.reason :=
  exactResult strictCheck strictReached r

theorem gateExact (r : Outcome) : OutcomeOf gate r ↔ r = .terminated Boundary.reason :=
  exactResult gateCheck gateReached r

theorem permittedExact (r : Outcome) : OutcomeOf permitted r ↔ r = .normal 38 :=
  exactResult permittedCheck permittedReached r

theorem declinedExact (r : Outcome) : OutcomeOf declined r ↔ r = .normal 34 :=
  exactResult declinedCheck declinedReached r

theorem recoveredExact (r : Outcome) : OutcomeOf recovered r ↔ r = .normal 38 ∨ r = .normal 193 := by
  refine ⟨fun path => ?_,?_⟩
  · obtain ⟨_,reached,done⟩ := path
    cases done
    obtain ⟨_,run⟩ := reaches_iff.mp reached
    exact (Recovery.observed run).2
  · rintro (rfl | rfl)
    · exact Applications.Restoration.onThrow
    · exact Applications.Restoration.onReturn

theorem missingStop (Q : Int → Prop) :
    ¬ VerifiedMain strict Q (fun _ => False) ∧ ¬ VerifiedMain gate Q (fun _ => False) :=
  ⟨fun h => h.outcome strictReached,fun h => h.outcome gateReached⟩

theorem wrongCatch : ¬ Boundary.Verified strict 38 (.caught 38) ∧
    ¬ Boundary.Verified permitted 38 (.stopped Boundary.reason) :=
  ⟨fun proof => proof.caught.outcome strictReached,fun proof => proof.stopped.outcome permittedReached⟩

theorem wrongRecoveryHistory {w : Word} (wrong : w ≠ [Guard.event]) :
    ¬ Walk recovered .all (initial recovered) w (.final (.normal 38)) :=
  fun run => wrong (Recovery.observed run).1

/-- A failing outcome before resumption refutes a proposed normally
    returning cleanup leaf. A single test stack suffices for this negative. -/
theorem escaping {p : Program} {d reason : String} {obj : Value} {m out : Memory} {w v : Word}
    (escape : Walk p .all (.live [.destroy d obj] [.num 0] m) v
      (.final (.terminated reason))) :
    ¬ Dispose p d obj m out w := by
  intro proof
  have finish : To p (.live [] [.num 0] out) (.final (.normal 0)) := Segment.one rfl rfl
  obtain ⟨_,_,_,last⟩ := ((proof [] [.num 0]).trans finish).factor escape
  cases last with
  | cons impossible _ => cases impossible

theorem omitted (main : Stmt) (c : Guard.Caller) (n a b : Int) (u : Bool) (id : String) :
    let p := Recovery.header main
    (Recovery.localBefore c n a b u id).actions ≠ (Recovery.second p c n a b u).jobs ∧
    (Recovery.localBefore c n a b u id).actions ≠
      (Recovery.first (p := Applications.Restoration.Header.unit main) c n a b u id).jobs := by
  have order := (Recovery.generated (Recovery.header main) c n a b u id).1
  have length := (Recovery.generated (Recovery.header main) c n a b u id).2.1
  rw [order]
  exact ⟨fun bad => (by decide : 2 ≠ 1) (length.symm.trans (congrArg List.length bad)),
    fun bad => (by decide : 2 ≠ 1) (length.symm.trans (congrArg List.length bad))⟩

#print axioms strictExact
#print axioms permittedExact
#print axioms gateExact
#print axioms declinedExact
#print axioms recoveredExact
#print axioms wrongCatch
#print axioms missingStop
#print axioms omitted
#print axioms escaping
#print axioms wrongRecoveryHistory
#print axioms nested
#print axioms Plan.cover
#print axioms Plan.path
end BoundaryReplay.Controls
