import tests.framework.lowering.SymbolicComplete

/-! Keep the result and clock of the typed tree and of the imported
    invocation visible independently. No runtime hypothesis is needed
    beyond the successful certificate for this call. -/
namespace Theseus.Framework.Lower.Entry

theorem Complete.typed {f : Fn} {p : Program} {site : String} {a : Actual f}
    {m : Memory} {out : Outcome} {i j : Nat} (proof : Complete p site a m out i j)
    (n : Nat) (v : Outcome) :
    FromCall site a m n (.afterBind (.final v)) ↔ v = out ∧ (n = i ∨ n = j) := by
  rw [← proof.results,proof.paths]
  constructor
  · intro path
    exact ⟨_,path,rfl⟩
  · rintro ⟨q,path,imageEq⟩
    cases q with
    | pending => cases imageEq
    | afterBind state =>
      cases state with
      | live => cases imageEq
      | final answer =>
        change State.final answer = State.final v at imageEq
        cases imageEq
        exact path

def Exact {f : Fn} (p : Program) (site : String) (a : Actual f) (m : Memory)
    (value : Int) (cost : Nat) : Prop :=
  ∀ n v, (FromCall site a m n (.afterBind (.final v)) ↔ v = .normal value ∧ n = cost) ∧
    (Steps p .all n (call site a m) (.final v) ↔ v = .normal value ∧ n = cost)

theorem Complete.exactCost {f : Fn} {p : Program} {site : String} {a : Actual f}
    {m : Memory} {value : Int} {k : Nat} (proof : Complete p site a m (.normal value) k k) :
    Exact p site a m value k := by
  intro n v
  simp only [proof.typed,proof.results,or_self, and_self]

end Theseus.Framework.Lower.Entry

namespace Theseus.Tests.Lowering.Symbolic
open Framework.Lower Framework.Lower.Entry EntryChecked

theorem findExact (site : String) (key : Int) :
    Exact program site (findArg ⟨1,0⟩) (findCaller (.num key))
      ((visited.find? (· == key)).getD 6) ((search key).2 + 1) :=
  (allFind site key).exactCost

theorem sumExact (site : String) (limit : Int) :
    Exact program site (sumArg limit) {} (reach limit 0 visited) ((accumulate limit).2 + 1) :=
  (allSum site limit).exactCost

#print axioms Complete.typed
#print axioms Complete.exactCost
#print axioms findExact
#print axioms sumExact
end Theseus.Tests.Lowering.Symbolic
