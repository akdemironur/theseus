import Theseus.Logic.CounterLink
import Theseus.Logic.LoopLink
import Theseus.Logic.ReferenceLink
import Theseus.Logic.Witnesses

/-! Only combined results import both the universal proofs and witnesses. -/
namespace Theseus.Logic

theorem reference_exact (o : Outcome) : OutcomeOf reference o ↔ o = .normal 82 :=
  ⟨reference_verified.only, fun h => h.symm ▸ reference_witness⟩

theorem bumpMany_exact (o : Outcome) : OutcomeOf bumpMany o ↔ o = .normal 42 :=
  ⟨bumpMany_verified.only, fun h => h.symm ▸ bumpMany_witness⟩

theorem bumpManyPrefix_exact (o : Outcome) : OutcomeOf bumpManyPrefix o ↔ o = .normal 42 :=
  ⟨bumpManyPrefix_verified.only, fun h => h.symm ▸ bumpManyPrefix_witness⟩

theorem counter_exact (o : Outcome) : OutcomeOf counter o ↔ o = .normal 42 :=
  ⟨counter_verified.only, fun h => h.symm ▸ counter_witness⟩

theorem orderFault_unsafe (Q : Int → Prop) (T : String → Prop) :
    ¬VerifiedMain orderFault Q T :=
  fun h => h.outcome orderFault_fault

theorem overflow_unsafe (Q : Int → Prop) (T : String → Prop) :
    ¬VerifiedMain overflow Q T :=
  fun h => h.outcome overflow_witness

end Theseus.Logic
