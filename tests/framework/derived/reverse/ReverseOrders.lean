import ReverseResults
import BridgeResults

/-! Only this comparison sees both installed clients. Each implication uses
    the universal proof on the left and the separate witness on the right. -/
namespace ReversePair.Orders
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.RollbackTrace
open Combined Combined.Native DerivedPair
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem sameInputs :
    ab.entry.fn = ba.entry.fn ∧ projected = projection ∧
    requirements projection ba = projection.contract ba ∧
    requirements projected ab = projected.contract ab ∧
    Pair.clientAB.funcs[1]? = some ab.advance.fn ∧
    Pair.clientAB.funcs[15]? = some ab.destroy.fn ∧
    Pair.clientBA.funcs[6]? = some ba.advance.fn ∧
    Pair.clientBA.funcs[1]? = some ba.destroy.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem installations :
    Owner.Client.Complete Pair.clientAB 7 19 Reachable.entries ∧
    Owner.Client.Complete Pair.clientBA 7 19 Reachable.entries :=
  ⟨Consumer.installed,Client.installed⟩

variable {w : Word} {o : Outcome}

theorem forward (path : Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o)) :
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) := by
  obtain ⟨rfl,rfl⟩ := Bridge.allPaths path
  exact Reachable.walkBA

theorem backward (path : Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o)) :
    Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) := by
  obtain ⟨rfl,rfl⟩ := ReversePair.allPaths path
  exact Reachable.walkAB

theorem observations (word : Word) (out : Outcome) :
    Walk Pair.clientAB .all (initial Pair.clientAB) word (.final out) ↔
    Walk Pair.clientBA .all (initial Pair.clientBA) word (.final out) :=
  ⟨forward,backward⟩

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let hidden := [`Combined.verify,`Combined.Install.completeAB,`Combined.Install.completeBA,
    ``Consumer.witness,``Client.witness,``Library.Execution.witness]
  let abUse := [``Consumer.installed,``Install.destroyAB,``LinkedShift.destroy]
  let baUse := [``Client.installed,``Install.advanceBA,``Transported.advance,``LinkedShift.toBA]
  checkPass env [``sameInputs] (hidden ++ abUse ++ baUse) [``projected,``projection]
  checkPass env [``installations] (hidden ++ [``Reachable.walkAB,``Reachable.walkBA,``record])
    (abUse ++ baUse ++ [``Framework.Transport.method])
  checkPass env [``forward] (hidden ++ baUse ++ [``Reachable.walkAB])
    (abUse ++ [``Bridge.allPaths,``Reachable.walkBA])
  checkPass env [``backward] (hidden ++ abUse ++ [``Reachable.walkBA])
    (baUse ++ [``ReversePair.allPaths,``Reachable.walkAB])
  checkPass env [``observations] hidden [``forward,``backward]

#print axioms sameInputs
#print axioms installations
#print axioms forward
#print axioms backward
#print axioms observations
end ReversePair.Orders
