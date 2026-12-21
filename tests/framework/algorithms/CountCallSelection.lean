import CountExpressions

/-! Select a materialized count provider from a specialization in the
imported caller. The query receives only a path and an optional constraint.
Its agreement with the separate signature-based selection is checked below. -/
namespace Theseus.Tests.CountCallSelection
open Framework Framework.Algorithm Framework.Algorithm.Count CountExpressions
open Library Logic Logic.Indexed

variable (t : Kind) (r : Mode)

/-- The call rule uses the selected provider and the existing input and
operand proofs, with every argument order and an arbitrary caller frame. -/
theorem invoke {γ : Iris.GName} {k : Code} {vs : Stack} (phase : Object.Ordinary k)
    {e : Expr} (actual : (Occurrence.Node.stmt caller.fn.body).atPath [slot t r,0] =
      some (.expr e)) :
    Rule γ Pair.a (.live (.eval e :: k) vs (memory t r)) (memory t r)
      (borrowed γ (range t r) 0 (values t)) k vs
      (result γ (range t r) (memory t r) (values t)) := by
  cases actual.symm.trans (site t r).resolves
  obtain ⟨_,_,_,_,_,_,ok⟩ := agreement t r (decision t r)
  obtain ⟨l,b,c⟩ := CountExpressions.operands t r
  exact ok.implementation.apply (input t r) phase l b c

def reason {α : Type} : Part.Query α → List String
  | .ok _ => []
  | .error parts => parts.take 3

theorem ambiguous :
    reason (select Pair.a_declarations (.free "hit_count")) =
      ["ambiguous definition","hit_count","candidates"] := rfl

def rawSigned := "int (const int *&, const int *const &, int)"

theorem matching : choose [10,0] (some rawSigned) =
    .ok ⟨CountSelection.selected .signed .raw,.signed,.raw⟩ := rfl

theorem crossed :
    reason (choose [12,0] (some rawSigned)) =
      ["no matching definition for","hit_count","available"] := rfl

theorem operandPath :
    choose [slot t r,0,0] = .error ["expected a three-operand specialization"] := by
  cases t <;> cases r <;> rfl

#print axioms invoke
#print axioms ambiguous
#print axioms matching
#print axioms crossed
#print axioms operandPath

end Theseus.Tests.CountCallSelection
