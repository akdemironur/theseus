import tests.framework.AuditModules
import Theseus.Framework.Invoke

/-! Match every candidate endpoint in each worker, including explicit
re-elaboration. The caller and witness are checked independently. -/
namespace InvokeCases.Check
open Lean Meta Elab Command Theseus Theseus.Tests Theseus.Logic

elab "#cpp_expect " decl:ident " : " target:term : command => do
  let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo decl)
  liftTermElabM do
    let t ← Term.elabType target
    Term.synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    if t.hasMVar || t.hasSorry then throwError "unspecified endpoint"
    unless ← isDefEq (← getConstInfo name).type t do
      throwError "changed endpoint {name}"
    logInfo m!"matched {name}"

def verify (env : Environment) (r : Name)
    (blocked required : List Name) (body : Bool := true) : CoreM Unit := do
  let live := [r ++ `caller, r ++ `verified]
  let probes := [r ++ `witness,``Library.Execution.witness]
  let installed := if body then [r ++ `body] else []
  checkPass env [r ++ `witness] (live ++ installed ++ blocked ++ [``VerifiedMain]) [``Library.Execution.witness]
  checkPass env [r ++ `caller] (installed ++ blocked ++ probes) []
  checkPass env [r ++ `verified] (blocked ++ probes) ([r ++ `caller] ++ installed ++ required)
  checkPass env [r ++ `safe] probes [r ++ `verified,``adequacy]
  checkPass env [r ++ `outcome] blocked [r ++ `verified,r ++ `witness,``VerifiedMain.only]
  checkPass env [r ++ `linked,r ++ `lookup] (live ++ probes) [``Header.Linked,r ++ `selected]

syntax "#cpp_result " ident " (" term ", " term ", " term ", " term ")" : command
macro_rules
  | `(#cpp_result $n:ident ($h:term,$p:term,$a:term,$key:term)) => do
    let label (part : Name) := mkIdentFrom n (n.getId ++ part)
    let answer := label `outcome
    let verified := label `verified
    let safe := label `safe
    let witness := label `witness
    let selected := label `selected
    let linked := label `linked
    let lookup := label `lookup
    `(
      #cpp_expect $answer : ∀ o, OutcomeOf $p o ↔ o = .normal $a
      #cpp_expect $verified : VerifiedMain $p (· = $a) (fun _ => False)
      #cpp_expect $safe : NormalResult $p $a
      #cpp_expect $witness : OutcomeOf $p (.normal $a)
      #cpp_expect $linked : Header.Linked $h $p
      #cpp_expect $lookup : (Program.funcs $p).find? (·.name == $key) =
        some (Framework.Definition.fn $selected)
    )

end InvokeCases.Check
