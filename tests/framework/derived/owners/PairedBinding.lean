import PairedProvider

/-! Bind an entry shape to a real constructor and field. The two selected
    declarations are parameters to the rule, including the layout and ABI. -/
namespace DerivedPair.Shape
open Theseus Theseus.Framework

macro "cpp_provision " r:term:arg ctor:term:arg member:term:arg : term =>
  `(provision (q := cpp_select% (inputOf $ctor)) (f := Member.field $member |>.id)
      $r (by decide +kernel) (by unfold Logic.Fits; decide +kernel) (by
        refine ⟨fun m name j sc x => ?_⟩
        refine Destination.Constructor.select $ctor (Member.layout $member)
          rfl rfl rfl rfl ?_ rfl rfl rfl (by decide +kernel) ?_ (fun _ _ _ => rfl)
        · change Memory.layout _ _ (Member.layout $member).record.fields = _
          rfl
        · change (cpp_select% (inputOf $ctor)).id ≠ "this"
          decide +kernel))

end DerivedPair.Shape

namespace ProjectedScope
open Theseus Theseus.Framework DerivedPair Combined.Native
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def pointerAB := cpp_select% (field Pair.clientAB_declarations "OwnerCell" "ptr")
def pointerBA := cpp_select% (field Pair.clientBA_declarations "OwnerCell" "ptr")

theorem provideAB : forward.Provision Pair.clientAB ab.b ab.ctor (Owner.Move.view pointerAB.field.id) :=
  cpp_provision forward ab.adopt pointerAB

theorem provideBA : reverse.Provision Pair.clientBA ba.b ba.ctor (Owner.Move.view pointerBA.field.id) :=
  cpp_provision reverse ba.adopt pointerBA

end ProjectedScope
