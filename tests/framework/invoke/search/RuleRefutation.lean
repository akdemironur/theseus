import OpenContract
import tests.framework.invoke.Reach

/-! A separate check after the open proof. No caller proof is imported.
    A single legal execution refutes every completion with the opposite
    cleanup order, whatever its claimed return value or slot count. -/
namespace InvokeCases.Isolated.RuleRefutation
open Theseus Theseus.Logic Iris Iris.BI Combined.Native ProjectedScope
local bi (IProp CppGF)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem reversed (value : Int) (slots : Nat) :
    ¬ Owner.Client.Complete Pair.clientAB value slots (forward.history ab.b).reverse := by
  intro done
  let post : Logic.Post := fun events _ => iprop(⌜events = (forward.history ab.b).reverse⌝)
  have checked : ∀ γ, iprop(initialWorld γ (initial Pair.clientAB) ⊢
      wp Pair.clientAB (initial Pair.clientAB) [] post) := by
    intro γ
    apply done
    intro out scopes _ _
    have empty : out.actions = [] := by simp [Memory.actions,scopes,Memory.interleaveExits]
    apply (Arguments.mainReturn empty).wp
    apply wp_end
    unfold post
    iintro _
    ipureintro
    rfl
  have order : Reach.expected = forward.history ab.b := rfl
  have wrong : Reach.expected = (forward.history ab.b).reverse :=
    closed_post checked Reach.order .rfl
  rw [← order] at wrong
  exact (by decide : Reach.expected ≠ Reach.expected.reverse) wrong

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  for name in [`InvokeCases.CombinedAB.caller,`InvokeCases.Isolated.RuleControls.checked,
      `Combined.Native.clientAB,`Combined.main,`ProjectedScope.provideAB] do
    if env.contains name then throwError "visible prior declaration {name}"
  let axioms ← Lean.collectAxioms ``reversed
  unless axioms.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do
    throwError "unexpected assumptions {axioms}"
  Lean.logInfo m!"refuted reversed completion by actual trace, axioms {axioms}"

end InvokeCases.Isolated.RuleRefutation
