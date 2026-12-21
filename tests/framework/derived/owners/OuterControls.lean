import OuterBinding

/-! Distinguish support from equality of the old and new tickets.
    A different local and initializer exercise just the declaration proof. -/
noncomputable section
namespace ProjectedScope.Outer.Controls
open Theseus Theseus.Logic Accumulator Accumulator.Client Combined.Native
open scoped DerivedPair.Shape

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem stale (id : String) (n : Int) :
    ¬ TransportSource.SupportsA (Single.installed id n) (Single.site id) := by
  intro shifted
  have old := Single.live (id := id) (n := n)
  have eq := Option.some.inj (Option.some.inj (old.direct.present.symm.trans shifted.direct.present))
  have wrong := congrArg (fun b => b.fields.map Theseus.Member.id) eq
  exact (by decide +kernel : [valueDef.field.id] ≠ [memberBA.field.id]) wrong

theorem differentLocal (d : Plan) (name : String) (other : name ≠ d.id) :
    ¬ Local (Single.installed d.id d.start) name (Single.site d.id).loc := by
  intro l
  have eq := l.lookup
  simp [Memory.lookup,Single.installed,Single.activation,Single.scopes,
    Memory.schedule,List.lookup,beq_eq_false_iff_ne.mpr other] at eq

def moved : DerivedPair.Shape :=
  {reverse with counter := {reverse.counter with
    id := reverse.counter.id ++ "_next", start := reverse.counter.start + 1}}

def newLocal : Lifetime Pair.clientBA ba.a TransportSource.viewA moved.counter localCost := by
  fail_if_success exact lifeBA
  exact cpp_lifetime moved ba.a shifted

theorem changed :
    moved.counter.id ≠ reverse.counter.id ∧ moved.counter.start ≠ reverse.counter.start ∧
    newLocal.installed.blocks.size = 1 + localCost :=
  ⟨by decide +kernel,by decide +kernel,newLocal.slots⟩

#print axioms stale
#print axioms differentLocal
#print axioms changed
end ProjectedScope.Outer.Controls
