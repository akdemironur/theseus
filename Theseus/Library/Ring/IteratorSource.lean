import Theseus.Library.Ring.IteratorResult
import Theseus.Library.Ring.IteratorRules
import Theseus.Library.Ring.CtorPublish

/-! The selected non-const begin and end definitions construct exactly
one result. Both call the same two-parameter iterator constructor. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

namespace Source

def indexField : Param := ⟨indexId,.ulong,false⟩
def parentField : Param := ⟨parentId,.ptr (.record ringName),false⟩

def iteratorRecord : Record :=
  ⟨iteratorName,[indexField,parentField],none,[],false,[]⟩

def iteratorCtorName :=
  "_ZN6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEC1EmPS6_"

def indexInit : Expr := readVar "1095:14" "d3" .ulong
def parentInit : Expr := readVar "1096:14" "d4" (.ptr (.record ringName))

def iteratorCtorBody : Stmt :=
  .seq [.fieldInit indexField indexInit,.fieldInit parentField parentInit,.block []]

def iteratorCtorParams : List Param :=
  [⟨"this",.ptr (.record iteratorName),false⟩,⟨"d3",.ulong,false⟩,
   ⟨"d4",.ptr (.record ringName),false⟩]

def iteratorCtor : Func := ⟨iteratorCtorName,iteratorCtorParams,.void,iteratorCtorBody,true⟩

def iteratorSize : Expr := .call (info "636:26" .ulong) sizeName [constAddress "636:26"]

end Source

namespace Destination
open Source

def info : Destination → Info
  | .past _ => Source.info "636:16" (.record iteratorName)
  | _ => Source.info "621:16" (.record iteratorName)

def indexExpr : Destination → Expr
  | .past _ => iteratorSize
  | _ => initZero "621:26"

def ptrExpr : Destination → Expr
  | .past _ => Source.readVar "636:34" "this" (.ptr (.record ringName))
  | _ => Source.readVar "621:29" "this" (.ptr (.record ringName))

def construct (dest : Destination) : Expr :=
  .construct dest.info iteratorCtorName [dest.indexExpr,dest.ptrExpr]

def result (dest : Destination) : Expr := .cleanup dest.info dest.construct

theorem type (dest : Destination) : dest.info.ty = .record iteratorName := by cases dest <;> rfl

end Destination
namespace Source

variable {p : Program} (link : Header.Linked library p)
include link

theorem endpoint_def (dest : Destination) : p.funcs.find? (·.name == dest.name) =
    some (observer dest.name (.record iteratorName) dest.result) := by
  cases dest <;> exact link.function rfl

theorem iterator_def : p.records.find? (·.name == iteratorName) = some iteratorRecord :=
  link.record rfl

theorem iterator_ctor_def : p.funcs.find? (·.name == iteratorCtorName) = some iteratorCtor :=
  link.function rfl

theorem iterator_shape : Memory.layout p.records (p.records.length+1) iteratorRecord.fields =
    .ok ⟨16,8,[(0,8),(8,8)]⟩ := by
  obtain ⟨tail,eq⟩ := List.prefix_iff_eq_take.mpr link.records
  rw [← eq,List.length_append,Nat.add_comm library.records.length]
  rfl'

end Source
end Theseus.Library.Ring
