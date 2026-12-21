import AuxiliaryReverse
import AuxiliaryChecksum
import tests.framework.AuditParts

namespace Theseus.Tests.AuxiliaryControls
open Framework.Segments Logic Logic.Indexed Library Library.IntList ChainView AuxiliaryCases
open Iris Iris.BI
local bi (IProp CppGF)

/-- Handwritten comparator in a downstream module. It cannot enter
the imported discovery or replay environment. -/
theorem explicit (xs : List Node) (b : Addr) (ys : Batch) :
    relink shape b ys xs = shape.rows xs.reverse b ++ ys := by
  induction xs generalizing b ys with
  | nil => rfl
  | cons x xs ih =>
    rw [relink,ih,List.reverse_cons,shape.rows_append,Shape.rows,Shape.front,Shape.front,
      Shape.rows,List.append_nil,List.append_assoc]

theorem explicitParent (γ : GName) (xs : List Node) :
    tickets γ (relink shape .null [] xs) = tickets γ (shape.rows xs.reverse .null) := by
  rw [explicit,List.append_nil]

/-- A discarded orientation really does reverse the order of two
different owner keys even when the payloads agree. -/
theorem wrongOrder :
    relink shape .null (node two .null) [one] ≠
      node two .null ++ shape.rows [one].reverse .null := by
  intro wrong
  have firstKey := congrArg (fun xs => xs.head?.map (fun row => row.1.1)) wrong
  change some 1 = some 4 at firstKey
  contradiction

theorem invalidSibling :
    ¬ ∀ xs ys : List Node, relink shape .null [] xs = shape.rows ys.reverse .null := by
  intro same
  have bad := same [one] []
  contradiction

theorem unlicensedTarget (_xs _ys : List Node) (_γ : GName) : True := by
  fail_if_success
    have sibling : relink shape .null [] _xs = shape.rows _ys.reverse .null := by cpp_aux
  fail_if_success
    have stale : tickets _γ (relink shape .null [] _xs) =
        tickets _γ (shape.rows _xs.reverse one.loc) := by cpp_aux_replay 3
  fail_if_success
    have bad : relink shape .null [] _xs = shape.rows _xs .null := by cpp_aux
  trivial

theorem explicitFallback (xs : List Node) (γ : GName) :
    tickets γ (relink shape .null [] xs) = tickets γ (shape.rows xs.reverse .null) := by
  fail_if_success cpp_aux_limited 3 64
  fail_if_success cpp_aux_limited 24 1
  fail_if_success cpp_aux_limited 25 64
  fail_if_success cpp_aux_limited 24 65
  fail_if_success cpp_aux_replay 2
  fail_if_success cpp_aux_replay 6
  exact explicitParent γ xs

open Lean Meta Framework.Auxiliary

/-! A genuine rewrite cycle after exposing reverseAux at the empty
seed. Both public equations are valid, but their repeated state must
be recognized and reported separately from a failed conjecture. -/
run_meta do
  let nat := mkConst ``Nat
  let list := mkApp (mkConst ``List [.zero]) nat
  let nil := mkApp (mkConst ``List.nil [.zero]) nat
  withLocalDeclD `xs list fun xs => do
    let left ← mkAppM ``List.reverseAux #[xs,nil]
    let goal ← mkEq left xs
    let attempt ← normalize goal (← rulesFor publicRules) defaultBounds.rewrites
    match attempt with
    | .success _ => throwError "an invalid model equality was solved"
    | .residual reason used =>
      unless reason == "rewrite cycle" && used == [``List.reverseAux_eq_append,``List.append_nil] do
        throwError "unexpected residual {reason} after {used}"
      logInfo m!"detected {reason} after {used}"

/-! Check the imported proof graph, following both types and bodies.
The explicit comparator was declared too late to act as a hint. -/
run_meta do
  let env ← getEnv
  let forbidden := [``ChainView.assemble,``ChainView.recovered,``ChainView.reverseDerived,
    ``explicit,``explicitParent]
  checkPass env [``AuxiliaryCases.generated] forbidden
    [``List.rec,``List.reverse_cons,``Shape.rows_append,``relink]
  checkPass env [``AuxiliaryReverse.client] forbidden
    [``AuxiliaryCases.generated,``AuxiliaryReverse.operation,``ChainView.turn,``ChainView.finish,
      ``Applications.Nodes.reversePath]
  checkPass env [``AuxiliaryChecksum.client] forbidden
    [``AuxiliaryChecksum.replay,``AuxiliaryChecksum.divide,``Shape.split,``Shape.append,
      ``InvariantList.invocation]
  logInfo "checked both independent client dependency paths"

#print axioms explicitFallback
#print axioms wrongOrder
end Theseus.Tests.AuxiliaryControls
