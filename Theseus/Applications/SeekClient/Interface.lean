import Theseus.Applications.SeekClient.Observe
import Theseus.Framework.AggregateMode

/-! Interpret the public aggregate arguments. The first two fields select
the loaned slice. The result, guards and charges all follow from the same
public operation dictionary. -/
namespace Theseus.Applications.SeekClient
open Library.Search Library.Search.Caller
open Framework.Part Logic

structure Request where
  file : File
  input : Input
  probe : Option Probe

def selection : Ty → Query Selection
  | .array .int 2 => .ok .int2
  | .array .int 4 => .ok .int4
  | .array .uint 2 => .ok .uint2
  | .array .uint 4 => .ok .uint4
  | _ => .error ["unselected array element type or capacity"]

def modeFor (d : Template) (call : Framework.Aggregate.Use) : Query Mode := do
  if call.key == d.fn .raw then return .raw
  if call.key == d.fn .object then return .object
  throw [call.site,"wrong specialization for array",call.key]

def request (src : Framework.Aggregate.Source) : Query Request := do
  let c ← selection src.array.param.ty
  let mode ← modeFor c.template src.last
  let [first,last,key] := src.record.items
    | throw [src.record.start,"expected first, last and key"]
  let xs := src.array.items.map (·.value)
  unless 0 ≤ first.value ∧ first.value ≤ last.value ∧ last.value.toNat ≤ xs.length do
    throw [src.record.start,"invalid search interval"]
  let i := first.value.toNat
  let j := last.value.toNat
  let a := Input.mk c mode (xs.take i) ((xs.drop i).take (j-i)) (xs.drop j) key.value
  let fields := Locations.mk src.record.start fun
    | .first => first.info.atLoc
    | .last => last.info.atLoc
    | .key => key.info.atLoc
  let item := fun n => (src.array.items[n]?.map (·.info.atLoc)).getD src.array.start
  let f := File.mk src.array.param.id src.record.param.id src.array.start item fields
    src.conversion src.last.site src.last.first src.last.second
  let probe ← match src.probe with
    | none => pure none
    | some (g,use) => do
      pure (some (Probe.mk g (← modeFor c.template use) use.site use.first use.second))
  return ⟨f,a,probe⟩

private instance (k : Scalar) (z : Int) : Decidable (k.fits z) := by
  cases k <;> unfold Scalar.fits <;> infer_instance

def accepts (q : Request) : Bool :=
  let a := q.input
  q.file.dataId != q.file.rangeId && a.full.length == a.d.capacity &&
    (a.key :: a.full).all (fun z => decide (a.d.kind.fits z)) &&
    decide (Scalar.signed.fits (q.probe.map (·.guard.answer) |>.getD 0))

theorem accepted {q : Request} (ok : accepts q = true) : Conditions q.file q.input := by
  simp only [accepts,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2⟩

instance interface : Framework.Aggregate.Interface Spec where
  Arguments := Request
  interpret := request
  index q := q.input.d
  answer q := observation q.input q.probe
  Entry p q := Starts p q.file q.input q.probe
  accepts := accepts
  verify := by
    rintro p ⟨f,a,probe⟩ entry ok spec
    have valid := accepted ok
    cases probe with
    | none => exact verify ⟨entry.record,entry.main⟩ valid spec
    | some x =>
      have fit := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2
      exact guarded entry valid spec fit

end Theseus.Applications.SeekClient
