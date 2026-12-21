import HistoryReads
import HistBind
import HistMove
import HistCompare
import HistLayout
import HistDrop

/-! Independent observations survive both transitive changes. The B
observer has moved. Rebuild it at its actual position before using it
on the subsequent version. -/
noncomputable section
namespace History
open Theseus Theseus.Framework Theseus.Framework.Binding Theseus.Library Theseus.Logic Theseus.Logic.Indexed Observers

def getBind := cpp_select% (select Pair.histBind_declarations (.method "Accumulator" "get")
  (some "int () const noexcept"))
def fieldBind := cpp_select% (field Pair.histBind_declarations "Accumulator" "value")

def getMove := cpp_select% (select Pair.histMove_declarations (.method "Accumulator" "get")
  (some "int () const noexcept"))
def fieldMove := cpp_select% (field Pair.histMove_declarations "Accumulator" "value")

def getCompare := cpp_select% (select Pair.histCompare_declarations (.method "Accumulator" "get")
  (some "int () const noexcept"))
def fieldCompare := cpp_select% (field Pair.histCompare_declarations "Accumulator" "value")

def getLayout := cpp_select% (select Pair.histLayout_declarations (.method "OwnerCell" "get")
  (some "int *() const noexcept"))
def fieldLayout := cpp_select% (field Pair.histLayout_declarations "OwnerCell" "ptr")

def getDrop := cpp_select% (select Pair.histDrop_declarations (.method "OwnerCell" "get")
  (some "int *() const noexcept"))
def fieldDrop := cpp_select% (field Pair.histDrop_declarations "OwnerCell" "ptr")

theorem accumulator :
    ClientA Pair.histBind getBind.key ∧ ClientA Pair.histMove getMove.key ∧
    ClientA Pair.histCompare getCompare.key :=
  ⟨installA (d := getBind) (f := fieldBind) ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
   installA (d := getMove) (f := fieldMove) ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
   installA (d := getCompare) (f := fieldCompare) ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩⟩

def shifted : Getter :=
  ⟨b.owner,b.record,b.member,read Pair.histLayout getLayout.key,getLayout.fn,
    (returned getLayout.fn).get (by rfl),rfl,rfl,rfl,rfl⟩

theorem position :
    Pair.b.funcs[2]? = some oldB.fn ∧ Pair.histLayout.funcs[1]? = some getLayout.fn ∧
    getLayout.signature = oldB.signature ∧ getDrop.fn = getLayout.fn ∧
    ¬Selected b getLayout fieldLayout := by
  refine ⟨rfl,rfl,rfl,rfl,fun h => ?_⟩
  have bad : some "examples/deterministic/b/owner.hpp:11:38" =
      some "examples/deterministic/b/owner.hpp:13:38" :=
    congrArg (fun x => (returned x).map (fun (e : Expr) => e.info.atLoc)) h.fn
  contradiction

theorem movedRead {p : Program} {m : Memory} {s : Unique.Site} {q : Unique.Point}
    (ready : OwnerDestroy.Ready m s q) : ReadAt p shifted m s.loc (Unique.ptr q) :=
  eval_read (Eval.member ((directB ready).self trivial) (memberB ready))
    (Method.slot ready.field) (Unique.ptr_readable q)

theorem shiftedRule {p : Program} {d : Definition p} {f : Framework.Member p}
    (sel : Selected shifted d f) : GoalB p d.key := by
  intro m s h support
  exact lift (valid := OwnerDestroy.Ready m s (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => sel.observe (directB ready) rfl (movedRead ready))
    (fun ready => ready.field.runtime) (preserveB support)

theorem owner :
    ClientB Pair.histLayout getLayout.key ∧ ClientB Pair.histDrop getDrop.key :=
  ⟨installB (shiftedRule (d := getLayout) (f := fieldLayout)
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩),
   installB (shiftedRule (d := getDrop) (f := fieldDrop)
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩)⟩

#print axioms accumulator
#print axioms position
#print axioms movedRead
#print axioms shiftedRule
#print axioms owner
end History
