import Theseus.Applications.ChainCallerSample
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode
import tests.framework.KernelDeps

/-! Recover the concrete application of the public rule from the open
    caller, independently of any implementation of the operations. -/
namespace Theseus.Tests.JointClient
open Framework Framework.Automatic Library.IntList Applications

def entry := cpp_select% (definition interleaved "main")

def selected : Option Theseus.Expr := do
  let .expr e ← (Occurrence.Node.stmt entry.fn.body).atPath [7,0] | none
  return e

def call := selected.get (by rfl)

theorem position : interleaved.funcs[8]? = some entry.fn ∧
    (Occurrence.Node.stmt entry.fn.body).atPath [7,0] = some (.expr call) :=
  ⟨rfl,rfl⟩

def pending : Site := ⟨"d13",5⟩
def rest : List Lists.Binding :=
  [.output "d12" 4 8, .chain ⟨"d11",1⟩ [⟨26,53⟩,⟨10,17⟩]]
def before : List Lists.Binding := .chain pending [⟨18,6⟩] :: rest
def after : List Lists.Binding := .chain pending [] :: rest

open Lean Elab Term in
private def application (v proof : Lean.Expr) : TermElabM Lean.Expr := do
  let some (.thmInfo t) := (← getEnv).checked.get.find? ``Lists.second
    | throwError "missing open client proof"
  let mut todo := [(mkApp2 t.value v proof).headBeta]
  let mut seen : Std.HashSet Lean.Expr := {}
  let mut hits := []
  while let e :: es := todo do
    todo := es
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app .. =>
      if e.isHeadBetaTarget then todo := e.headBeta :: todo
      else
        if e.isAppOfArity ``Lists.clear 18 then hits := e :: hits
        todo := e.getAppFn :: e.getAppArgs.toList ++ todo
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => todo := b :: todo
    | .letE _ _ value body _ => todo := body.instantiate1 value :: todo
    | _ => pure ()
  let [hit] := hits | throwError "expected a unique concrete clear"
  let args := hit.getAppArgs
  unless args[12]! == mkApp3 (mkConst ``Spec.invoke) (mkConst ``interleaved) v proof &&
      args[7]! == mkStrLit "d13" && args[8]! == mkStrLit "examples/library/list_interleaved.cpp:11:3" &&
      !hit.hasLooseBVars do
    throwError "unexpected dispatch or location"
  return hit

open Lean Elab Term in
elab "interleaved_clear% " v:term:arg proof:term:arg : term => do
  application (← elabTerm v none) (← elabTerm proof none)

theorem fromCaller {V : View} (spec : Spec interleaved V) :
    Expression (Lists.table V).book interleaved before 33 call .unit after 2 :=
  @(interleaved_clear% V spec)

run_meta do
  let env ← Lean.getEnv
  for m in [`Theseus.Applications.ChainAPI,`Theseus.Applications.ChainCallerNative,
      `Theseus.Applications.ChainCallerWitness,`tests.framework.JointDrain] do
    if env.header.moduleNames.contains m then throwError "unexpected provider {m}"
  let deny := [`Theseus.Applications.Nodes,`Theseus.Tests.JointDrain,`Theseus.Library.Execution]
  checkPass env [``Lists.second] deny [``Lists.clear,``Lists.patch,``Spec.invoke]
  checkPass env [``fromCaller] (``Lists.second :: deny)
    [``Lists.clear,``Lists.patch,``Spec.invoke,``interleaved]

#print axioms position
#print axioms fromCaller
end Theseus.Tests.JointClient
