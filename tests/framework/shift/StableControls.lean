import Stable

/-! Native identity, literal prefixes and in-memory negative controls.
Each mutation keeps the original label table and changes one definition.
Neither mutation is a claim about a translated C++ program. -/
namespace Pair.Stable
open Theseus Theseus.Framework

set_option maxHeartbeats 3000000

def access (body : Stmt) : Option String := do
  let .expr (.member _ _ id) ← (Occurrence.Node.stmt body).atPath [0,0,0,0,0] | none
  return id

theorem namesA :
    matchA.src.decl.signature = matchA.dst.decl.signature ∧
    access matchA.src.decl.fn.body = some "d1" ∧
    access matchA.dst.decl.fn.body = some "d6" ∧
    access matchA.src.normal = some "field:Accumulator:0" ∧
    matchA.src.normal = matchA.dst.normal :=
  ⟨rfl,rfl,rfl,rfl,matchA.normalized⟩

theorem namesB :
    matchB.src.decl.signature = matchB.dst.decl.signature ∧
    access matchB.src.decl.fn.body = some "d1" ∧
    access matchB.dst.decl.fn.body = some "d33" ∧
    access matchB.src.normal = some "field:OwnerCell:0" ∧
    matchB.src.normal = matchB.dst.normal :=
  ⟨rfl,rfl,rfl,rfl,matchB.normalized⟩

theorem noLiteralPrefix : ¬Header.Linked a clientBA ∧ ¬Header.Linked b clientAB := by
  constructor
  · intro link
    have eq : some "Accumulator" = some "OwnerCell" :=
      congrArg (fun rs => rs.head?.map Record.name) link.records
    contradiction
  · intro link
    have eq : some "OwnerCell" = some "Accumulator" :=
      congrArg (fun rs => rs.head?.map Record.name) link.records
    contradiction

/-- Pasting A's old definition into slot six keeps both name and signature.
Its original field ID now belongs to a different owner. -/
def stale : Program := {clientBA with funcs := clientBA.funcs.set 6 ShiftTest.aOriginal.fn}
def staleLabels : Declarations stale := ⟨clientBA_declarations.files⟩
def staleSite := cpp_select% (resolve advance staleLabels)

theorem changedLookup :
    staleSite.decl.key = ShiftTest.aShifted.key ∧
    staleSite.decl.signature = ShiftTest.aShifted.signature ∧
    stale.funcs.find? (·.name == ShiftTest.aShifted.key) = some ShiftTest.aOriginal.fn ∧
    stale.funcs.find? (·.name == ShiftTest.aShifted.key) ≠ some ShiftTest.aShifted.fn ∧
    access staleSite.decl.fn.body = some "d1" ∧
    staleSite.cell.layout.record.fields.find? (·.id == "d1") = none ∧
    stale.records[0]?.bind (fun r => (r.fields.find? (·.id == "d1")).map (fun _ => r.name)) =
      some "OwnerCell" ∧
    normalize advance a_declarations staleLabels =
      .error ["target member lookup or unsupported use"] := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  intro same
  have wrong : some "d1" = some "d6" :=
    congrArg (fun f : Option Func => f.bind (fun x => access x.body)) same
  contradiction

/-- The changed destructor is still selected, marked noexcept and named
by the record. Omitting delete is a discrepancy in the normalized body. -/
def noDelete : Func := {ShiftTest.bShifted.fn with body := .skip}
def leaky : Program := {clientAB with funcs := clientAB.funcs.set 15 noDelete}
def leakyLabels : Declarations leaky := ⟨clientAB_declarations.files⟩
def leakySite := cpp_select% (resolve destroy leakyLabels)

theorem changedCleanup :
    leakySite.decl.key = shiftedB.call.key ∧
    leakySite.decl.signature = shiftedB.signature ∧
    leakySite.cell.layout.record.dtor = some shiftedB.call.key ∧
    leaky.funcs.find? (·.name == shiftedB.call.key) = some noDelete ∧
    leaky.funcs.any (fun f => f.name == shiftedB.call.key && f.nonThrowing) = true ∧
    normalize destroy b_declarations leakyLabels = .error ["normalized body"] ∧
    ¬shiftedB.In leaky 3 15 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro bad
  have wrong : some Stmt.skip = some ShiftTest.bShifted.fn.body :=
    congrArg (Option.map Func.body) bad.fnAt
  cases wrong

/-- An extra same-key candidate cannot be hidden by a valid first match. -/
def duplicate : Program := {clientAB with funcs := clientAB.funcs ++ [noDelete]}
def duplicateLabels : Declarations duplicate := ⟨clientAB_declarations.files⟩

theorem ambiguous :
    duplicate.funcs.find? (·.name == shiftedB.call.key) = some shiftedB.fn ∧
    (Binding.read duplicate shiftedB.call.key).functions.length = 2 ∧
    normalize destroy b_declarations duplicateLabels = .error ["duplicate definition for",shiftedB.call.key] :=
  ⟨rfl,rfl,rfl⟩

#print axioms namesA
#print axioms namesB
#print axioms noLiteralPrefix
#print axioms changedLookup
#print axioms changedCleanup
#print axioms ambiguous
end Pair.Stable
