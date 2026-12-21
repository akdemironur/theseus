import OwnerSingle
import AB
import BA
import ClientAB
import ClientBA

/-! Concrete realizations. Rebind both the method parameter and the
    pointer field when A precedes B. The open consumer cannot see these
    IDs, either layout, the checked provider, or any executable here. -/
noncomputable section
namespace Owner.Native
open Theseus Theseus.Framework Theseus.Logic Theseus.Library Theseus.Logic.Indexed
open Iris Iris.BI Owner.Client Owner.Provider
local bi (IProp CppGF)

def shifted := cpp_select% (select Pair.ab_declarations (.method "OwnerCell" "transfer_to")
  (some "bool (OwnerCell &) noexcept"))
def ptr := cpp_select% (field Pair.ab_declarations "OwnerCell" "ptr")
def abIds : Move.Ids := ⟨ptr.field.id,(shifted.fn.params[1]?.get (by rfl)).id⟩

theorem positions :
    Pair.ab.funcs[17]? = some shifted.fn ∧ shifted.fn = abIds.fn ∧
    Pair.ab.records[3]? = some ptr.layout.record ∧ ptr.layout.record = abIds.layout ∧
    abIds.field = "d33" ∧ abIds.arg = "d34" ∧
    Pair.ba.funcs[3]? = some Move.selected.fn ∧
    Pair.ba.records[0]? = some Move.localIds.layout ∧
    (Occurrence.Node.stmt shifted.fn.body).atPath [0,1] = some (.stmt abIds.assign) ∧
    (Occurrence.Node.stmt shifted.fn.body).atPath [0,2] = some (.stmt abIds.clear) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ab : HeaderOps Pair.ab abIds := ⟨⟨by decide,rfl,rfl,rfl⟩,rfl⟩
theorem ba : HeaderOps Pair.ba Move.localIds := ⟨⟨by decide,rfl,rfl,rfl⟩,rfl⟩

theorem rejectStale : ¬ Move.Bound Move.localIds Pair.ab := by
  intro stale
  have bad := Option.some.inj (stale.lookup.symm.trans ab.send.lookup)
  have id := congrArg (fun f => f.params[1]?.map Param.id) bad
  change some "d2" = some "d34" at id
  contradiction

theorem combinedAB : Installed Pair.ab Pair.clientAB abIds :=
  install ab (by constructor <;> first | rfl | decide) rfl rfl

theorem combinedBA : Installed Pair.ba Pair.clientBA Move.localIds :=
  install ba (by constructor <;> first | rfl | decide) rfl rfl

def abMain := cpp_select% (definition Pair.clientAB "main")
def baMain := cpp_select% (definition Pair.clientBA "main")

def combined : Test :=
  let atPos := file "combined"
  ⟨true,atPos "9:9",atPos "9:10",atPos "9:29",errorAt (atPos "9:47") 2⟩

theorem mixedAB :
    CheckedTest abMain 19 [2,2] "d38" "d39" combined (Move.view abIds.field) :=
  checked combinedAB.ops rfl rfl

theorem mixedBA :
    CheckedTest baMain 19 [2,2] "d38" "d39" combined concrete :=
  checked combinedBA.ops rfl rfl

#print axioms positions
#print axioms rejectStale
#print axioms combinedAB
#print axioms combinedBA
#print axioms mixedAB
#print axioms mixedBA

end Owner.Native
