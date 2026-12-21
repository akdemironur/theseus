import Theseus.Framework.FiniteClient

/-! Use a local proof of the main entry equation for an abstract
    program. The ordinary finite client planner still selects and checks
    each public operation, all local effects and the final scope. -/
namespace Theseus.Framework.Finite.Parametric

scoped macro_rules
  | `(tactic| cpp_main) =>
    `(tactic| (apply Theseus.Logic.Source.Main.begin
               case entry => assumption))

end Theseus.Framework.Finite.Parametric
