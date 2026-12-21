import CombinedTotal
import CombinedDeclare
import CombinedLinks
import OwnerSafety

/-! Discharge the two instantiations of the same open consumer. These
    proofs depend only on all-choice rules and the exact source links.
    Reachability and concrete allocation traces are checked separately. -/
namespace Combined.Install
open Theseus Theseus.Logic Theseus.RollbackTrace

theorem completeAB : Owner.Client.Complete Pair.clientAB 7 19 (history Native.ab.b) :=
  Native.clientAB specAB lifeAB stableAB zeroAB runtimeAB Owner.Native.combinedAB.ops
    (active _) destroyAB declareAB

theorem verifiedAB : VerifiedMain Pair.clientAB (· = 7) (fun _ => False) :=
  completeAB.verified

theorem safeAB : NormalResult Pair.clientAB 7 := verifiedAB.normal

theorem traceAB {w : Word} {o : Outcome}
    (path : Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o)) :
    w = history Native.ab.b ∧ o = .normal 7 :=
  completeAB.observes path

theorem completeBA : Owner.Client.Complete Pair.clientBA 7 19 (history Native.ba.b) :=
  Native.clientBA specBA lifeBA stableBA zeroBA runtimeBA Owner.Native.combinedBA.ops
    (active _) destroyBA declareBA

theorem verifiedBA : VerifiedMain Pair.clientBA (· = 7) (fun _ => False) :=
  completeBA.verified

theorem safeBA : NormalResult Pair.clientBA 7 := verifiedBA.normal

theorem traceBA {w : Word} {o : Outcome}
    (path : Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o)) :
    w = history Native.ba.b ∧ o = .normal 7 :=
  completeBA.observes path

#print axioms completeAB
#print axioms verifiedAB
#print axioms safeAB
#print axioms traceAB
#print axioms completeBA
#print axioms verifiedBA
#print axioms safeBA
#print axioms traceBA

end Combined.Install
