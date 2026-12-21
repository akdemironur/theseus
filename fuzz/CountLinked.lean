import ShiftClient
import CountResolve
import Theseus.Framework.AlgorithmTemplate
import Lean

/-! Resolve the specialization under main's return. The client supplies no
overload spelling, iterator mode, scalar kind or expected count. -/
namespace Theseus.Tests.CountLinked
open Framework Framework.Algorithm.Count Logic Logic.Indexed

run_cmd do
  for mod in (← Lean.getEnv).header.moduleNames do
    if [`CountRuns,`CountExpressions,`CountAudit,`CountControls,`CountPositions,`CountCallAudit,
        `CountCallSelection,`Theseus.Library.Execution].contains mod ||
        [`Theseus.Applications,`Theseus.Trial,`tests].any (·.isPrefixOf mod) then
      throwError "unwanted dependency before linking the provider: {mod}"

def entry := cpp_select% (definition Pair.shifted "main")
def pick := cpp_select% (CountCallSelection.fromBody entry.fn.body [3,0])
def provider := CountSelection.dict pick.kind pick.mode
def target := cpp_select% (select Pair.shifted_declarations (.free "hit_count") none
  (some pick.decl.key))

theorem linked : Header.Linked Pair.a Pair.shifted := by
  constructor <;> first | rfl | decide

theorem programOrder :
    Pair.shifted.funcs = Pair.a.funcs ++ [entry.fn] ∧
    Pair.shifted.records = Pair.a.records ∧
    Pair.shifted.constantFns = Pair.a.constantFns ∧
    Pair.shifted_declarations.files = Pair.a_declarations.files := ⟨rfl,rfl,rfl,rfl⟩

/-- The main call selects exactly the header specialization already
checked at the corresponding materialization in bounded::instances. -/
theorem decision :
    CountCallSelection.fromBody entry.fn.body [3,0] = .ok pick ∧
    CountCallSelection.choose [CountExpressions.slot pick.kind pick.mode,0] = .ok pick :=
  ⟨rfl,rfl⟩

theorem agreement :
    pick.decl = CountSelection.selected pick.kind pick.mode ∧
    target = pick.decl.link linked ∧ target.signature = pick.decl.signature ∧
    target.key = provider.name ∧ target.fn = provider.fn ∧
    Pair.shifted.funcs[CountSelection.index pick.kind pick.mode]? = some target.fn ∧
    Accepted Pair.shifted provider := by
  obtain ⟨_,_,same,name,pos,body,ok⟩ :=
    CountCallSelection.agreement pick.kind pick.mode decision.2
  have eq : target = pick.decl.link linked := rfl
  rw [eq]
  refine ⟨same,rfl,pick.decl.signature_link linked,name,body,?_,ok.link linked⟩
  rw [programOrder.1,List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose]
  exact pos

theorem contract : Spec Pair.shifted provider :=
  CountCallSelection.contract pick.kind pick.mode linked

def ret := cpp_select% (Part.statement entry.fn.body 3)
def returned := cpp_select% (Part.expression ret)
def firstArg := cpp_select% (Part.operand returned 0)
def lastArg := cpp_select% (Part.operand returned 1)
def keyArg := cpp_select% (Part.operand returned 2)

def site : Occurrence.At Pair.shifted ⟨``Pair.shifted,[3,0]⟩ "main" entry.signature
    Pair.a.funcs.length (.expr returned) := ⟨entry,rfl,rfl,rfl,rfl⟩

theorem exactCall : ret = .ret (some returned) ∧
    returned = .specialization returned.info provider.name [firstArg,lastArg,keyArg] := by
  obtain ⟨_,_,_,name,_⟩ := agreement
  rw [← name]
  exact ⟨rfl,rfl⟩

/-- The actual return expression at an admissible incoming cut.
The client still owes setup, operand evaluations and final cleanup. -/
theorem rule {γ : Iris.GName} {k : Code} {vs : Stack} {w : Range provider}
    {m : Memory} {xs : List Int} (ready : Inputs w m xs) (phase : Object.Ordinary k)
    (first : Eval Pair.shifted firstArg m (.loc w.it.loc) m)
    (last : Eval Pair.shifted lastArg m (.loc w.stop.loc) m)
    (key : Eval Pair.shifted keyArg m (.num w.key) m)
    {e : Expr} (actual : (Occurrence.Node.stmt entry.fn.body).atPath [3,0] = some (.expr e)) :
    Rule γ Pair.shifted (.live (.eval e :: k) vs m) m
      (borrowed γ w w.first xs) k vs (result γ w m xs) := by
  cases actual.symm.trans site.resolves
  rw [exactCall.2]
  exact contract.apply ready phase first last key

#print axioms linked
#print axioms programOrder
#print axioms decision
#print axioms agreement
#print axioms contract
#print axioms exactCall
#print axioms rule

end Theseus.Tests.CountLinked
