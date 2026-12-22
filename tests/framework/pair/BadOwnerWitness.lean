import BadTransferB
import BadRecoverB
import Theseus.Library.Execution
import Theseus.Logic.WP

/-! One normal execution of each unchanged client refutes its public
    result. There is no provider proof or positive client theorem here. -/
namespace Owner.Bad
open Theseus Theseus.Logic
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem transferred : OutcomeOf Pair.badTransferB (.normal 1) :=
  Library.Execution.witness 512 (by decide +kernel)

theorem recovered : OutcomeOf Pair.badRecoverB (.normal 2) :=
  Library.Execution.witness 512 (by decide +kernel)

theorem contradicts {p : Program} {got wanted : Int} (w : OutcomeOf p (.normal got))
    (diff : got ≠ wanted) : ¬ VerifiedMain p (· = wanted) (fun _ => False) :=
  fun proof => diff (Outcome.normal.inj (proof.only w))

theorem transferRejected : ¬ VerifiedMain Pair.badTransferB (· = 12) (fun _ => False) :=
  contradicts transferred (by decide)

theorem recoveryRejected : ¬ VerifiedMain Pair.badRecoverB (· = 18) (fun _ => False) :=
  contradicts recovered (by decide)

theorem incompatible :
    ¬ (∀ o, OutcomeOf Pair.badTransferB o ↔ o = .normal 12) ∧
    ¬ (∀ o, OutcomeOf Pair.badRecoverB o ↔ o = .normal 18) :=
  ⟨fun h => (by decide : (1 : Int) ≠ 12) (Outcome.normal.inj ((h _).mp transferred)),
   fun h => (by decide : (2 : Int) ≠ 18) (Outcome.normal.inj ((h _).mp recovered))⟩

#print axioms transferred
#print axioms recovered
#print axioms contradicts
#print axioms transferRejected
#print axioms recoveryRejected
#print axioms incompatible
end Owner.Bad
