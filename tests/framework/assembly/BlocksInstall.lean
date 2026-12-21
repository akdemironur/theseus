import Blocks
import CombinedTotal
import CombinedDeclare
import CombinedLinks
import OwnerSafety

/-! Supply the two transported methods directly to the original open
    client. Only the declaration evidence changes in these two calls. -/
namespace Blocks
open Theseus Logic Framework Transport Combined Combined.Install
open ShiftTest (a b)
open TransportSource (viewA)

theorem toAB : b.Checked Pair.b Pair.clientAB ShiftTest.destroy 0 1 3 15 :=
  destroy.link Native.abChecked.link

theorem toBA : a.Checked Pair.a Pair.clientBA ShiftTest.advance 0 1 1 6 :=
  advance.link Native.baChecked.link

theorem release : Owner.Destroy Pair.clientAB Native.ab.b.destroy viewB := by
  intro γ m u h k vs support room
  have path := Transported.destroy toAB (h := h) γ vs k (inverseB support)
    (by rw [Action.size]; exact room)
  rw [b.involution] at path
  exact path

theorem step : Accumulator.Advance Pair.clientBA Native.ba.a.advance viewA := by
  intro γ m s n i k vs support range ordinary room
  have path := Transported.advance toBA γ i vs k (inverseA support) range ordinary
    (by rw [Action.size]; exact room)
  rw [a.involution] at path
  exact path

theorem first : Owner.Client.Complete Pair.clientAB 7 19 (history Native.ab.b) :=
  Native.clientAB specAB lifeAB stableAB zeroAB runtimeAB Owner.Native.combinedAB.ops
    (active _) release declareAB

theorem second : Owner.Client.Complete Pair.clientBA 7 19 (history Native.ba.b) :=
  Native.clientBA ⟨step,observerBA⟩ lifeBA stableBA zeroBA runtimeBA Owner.Native.combinedBA.ops
    (active _) destroyBA declareBA

theorem verifiedAB : VerifiedMain Pair.clientAB (· = 7) (fun _ => False) := first.verified
theorem verifiedBA : VerifiedMain Pair.clientBA (· = 7) (fun _ => False) := second.verified

#print axioms toAB
#print axioms toBA
#print axioms release
#print axioms step
#print axioms first
#print axioms second
#print axioms verifiedAB
#print axioms verifiedBA
end Blocks
