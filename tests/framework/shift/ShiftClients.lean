import CombinedTotal
import CombinedDeclare
import CombinedLinks
import OwnerSafety

/-! Hold the public client and every untested operation fixed. Only
    the shifted method changes between routes. No result theorem or
    execution witness is needed at this boundary. -/
namespace ShiftClients
open Theseus Logic Combined Combined.Install TransportSource

abbrev Advance := Accumulator.Advance Pair.clientBA Native.ba.a.advance viewA
abbrev Destroy := Owner.Destroy Pair.clientAB Native.ab.b.destroy viewB

theorem linkBA (method : Advance) : Owner.Client.Complete Pair.clientBA 7 19 (history Native.ba.b) :=
  Native.clientBA (V := viewA) ⟨method,observerBA⟩ lifeBA stableBA zeroBA runtimeBA
    Owner.Native.combinedBA.ops (active _) destroyBA declareBA

theorem linkAB (method : Destroy) : Owner.Client.Complete Pair.clientAB 7 19 (history Native.ab.b) :=
  Native.clientAB specAB lifeAB stableAB zeroAB runtimeAB Owner.Native.combinedAB.ops
    (active _) method declareAB

theorem mismatch (p : Program) (s : Word) :
    Owner.Client.Complete p 7 19 s → RollbackTrace.Walk p .all (initial p) s (.final (.normal 6)) →
    False := by
  intro checked path
  have h := (checked.observes path).2
  exact (by decide : (6 : Int) ≠ 7) (Outcome.normal.inj h)

#print axioms linkBA
#print axioms linkAB
#print axioms mismatch
end ShiftClients
