import OuterLife
import PairedPublic
import CombinedMethods

/-! The lifetime takes the decoded counter declaration. Resolve each member
    against the linked program and check construction at the mapped layout. -/
noncomputable section
namespace ProjectedScope.Outer
open Theseus Theseus.Framework Theseus.Logic Theseus.Framework.Transport
open Accumulator Accumulator.Client Combined.Native
open scoped DerivedPair.Shape

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def memberAB := cpp_select% (field Pair.clientAB_declarations "Accumulator" "value")
def memberBA := cpp_select% (field Pair.clientBA_declarations "Accumulator" "value")

theorem aligned : Preserves (rename valueDef.field.id memberAB.field.id) Supports := by
  change Preserves (⟨cls,valueDef.field.id,valueDef.field.id⟩ : Shift) Supports
  constructor <;> intro m s h <;> rw [identity] <;> exact h

theorem shifted :
    Preserves (rename valueDef.field.id memberBA.field.id) TransportSource.SupportsA :=
  ⟨TransportSource.supportA,Combined.Install.inverseA⟩

macro "cpp_lifetime " r:term:arg ids:term:arg map:term:arg : term =>
  `(lifetime (plan := DerivedPair.Shape.counter $r) (a := $ids) $map (by cpp_construct) rfl)

def lifeAB : Lifetime Pair.clientAB ab.a concrete forward.counter localCost :=
  cpp_lifetime forward ab.a aligned

def lifeBA : Lifetime Pair.clientBA ba.a TransportSource.viewA reverse.counter localCost :=
  cpp_lifetime reverse ba.a shifted

theorem stableAB : Combined.Stable concrete := fun live change => aligned.frame live change
theorem stableBA : Combined.Stable TransportSource.viewA := fun live change => shifted.frame live change

theorem zeroAB : lifeAB.installed.blocks[0]? = some none := by
  simp only [lifeAB,lifetime,Action.memory,Array.getElem?_map]
  rfl

theorem zeroBA : lifeBA.installed.blocks[0]? = some none := by
  simp only [lifeBA,lifetime,Action.memory,Array.getElem?_map]
  rfl

end ProjectedScope.Outer
