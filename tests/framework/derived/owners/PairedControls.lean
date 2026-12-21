import PairedBinding

/-! These are constructor fragments under the existing public pair. No
    interpretation or full program claim for a modified C++ entry. -/
namespace ProjectedScope.Controls
open Theseus Theseus.Framework Theseus.Logic Combined.Native DerivedPair
open scoped DerivedPair.Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def inputAB := cpp_select% (Shape.inputOf ab.adopt)
def inputBA := cpp_select% (Shape.inputOf ba.adopt)

/-- The same function name resolves at a different parameter ID. -/
theorem staleFormal : inputAB.key = inputBA.key ∧
    ¬ Shape.Select Pair.clientAB pointerAB.field.id inputBA := by
  refine ⟨rfl,fun sel => ?_⟩
  have bad := Option.some.inj (ab.adopt.found.symm.trans (sel.ctor {} "" 0 {} .null).code)
  have equal := congrArg (fun f => f.params.map Param.id) bad
  exact (by decide +kernel : ab.adopt.fn.params.map Param.id ≠ ["this",inputBA.id]) equal

theorem staleMember : ¬ Shape.Select Pair.clientBA pointerAB.field.id inputBA := by
  intro sel
  have bad := Option.some.inj
    (pointerBA.layout.found.symm.trans (sel.ctor {} "" 0 {} .null).layout)
  have equal := congrArg (fun c => c.fields.map Param.id) bad
  exact (by decide +kernel :
    pointerBA.layout.record.fields.map Param.id ≠ [pointerAB.field.id]) equal

/-- Lookup of two different roots cannot succeed through a single spelling. -/
theorem distinct {r : Shape} {b : Owner.Names} {W : Owner.View} {m out : Memory}
    (h : InvokeCases.Region.Entered b W m out (r.source m) (r.receiver m)
      (m.blocks.size+1) declarations) : r.left ≠ r.right := by
  intro eq
  have l := h.left
  change out.lookup r.left = _ at l
  rw [eq] at l
  have same := Except.ok.inj (l.symm.trans h.right)
  have blocks := congrArg (fun v => match v with
    | .loc a => a.block
    | _ => 0) same
  change m.blocks.size = m.blocks.size + 5 at blocks
  omega

def renamed : Shape :=
  {forward with left := forward.right, right := forward.left}

def maximum : Shape := {renamed with payload := 2147483647}
def beyond : Shape := {maximum with payload := maximum.payload + 1}

theorem moved :
    renamed.Provision Pair.clientAB ab.b ab.ctor (Owner.Move.view pointerAB.field.id) := by
  fail_if_success exact provideAB
  exact cpp_provision renamed ab.adopt pointerAB

theorem last :
    maximum.Provision Pair.clientAB ab.b ab.ctor (Owner.Move.view pointerAB.field.id) := by
  fail_if_success exact moved
  exact cpp_provision maximum ab.adopt pointerAB

theorem rejectsLarger : ¬ Fits beyond.payload := by
  fail_if_success
    have : beyond.Provision Pair.clientAB ab.b ab.ctor (Owner.Move.view pointerAB.field.id) :=
      cpp_provision beyond ab.adopt pointerAB
  unfold Fits
  decide +kernel

#print axioms staleFormal
#print axioms staleMember
#print axioms distinct
#print axioms moved
#print axioms last
#print axioms rejectsLarger
end ProjectedScope.Controls
