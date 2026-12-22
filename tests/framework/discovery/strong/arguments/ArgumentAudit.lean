import WindowClient
import Offset
import tests.framework.PackageScope

/-! The expected ABI, slot counts, domains and returns are independent
    of generated role definitions. Check the provider proofs and the
    separately compiled expression client in the installed environment. -/
namespace ArgumentAudit
open Theseus Framework Framework.Buffer Framework.Buffer.Scalar Args Lean Theseus.Tests

set_option maxRecDepth 8192

example : Contract (α := Fin 2 → Int) Sample.program "_Z6windowiPKiii"
    (layoutOf Window.selected fun a n x => [.int (x 0),.ptr a,.int (x 1),.int n])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 6)
    (fun xs x => xs.countP (fun y => decide (x 0 ≤ y ∧ y < x 1))) := Window.correct

example : Contract (α := Fin 3 → Int) Sample.program "_Z6offsetiiPKiii"
    (layoutOf Offset.selected fun a n x => [.int (x 0),.int n,.ptr a,.int (x 1),.int (x 2)])
    (fun xs x => xs.length ≤ 2147483647 ∧ -2147483648 ≤ x 0 ∧ x 0 + xs.length ≤ 2147483647)
    (fun _ => 7) (fun xs x => x 0 + xs.countP (fun y => decide (y < x 1 ∨ x 2 ≤ y))) :=
  Offset.correct

/-- Every admitted initial value also works on the null, empty view.
    The order below supplies the five arguments in reverse. -/
theorem emptyOffset (i : Info) (k : Code) (vs : Stack) (x : Fin 3 → Int)
    (fits : Logic.Fits (x 0)) :
    ∃ out, StateAt WindowClient.empty out 7 [] ∧
      Logic.To Sample.program (.live (.invoke i "_Z6offsetiiPKiii" [4,3,2,1,0] :: k)
        (.num (x 0) :: .num 0 :: .ptr ⟨0,0⟩ :: .num (x 1) :: .num (x 2) :: vs)
        WindowClient.empty.caller) (.live k (.num (x 0) :: vs) out) := by
  have legal : Offset.allowed [] x := by
    simpa [Offset.allowed, Logic.Fits] using fits
  have call := (Offset.correct WindowClient.empty x legal (by decide) i k vs [4,3,2,1,0]
    (.num (x 0) :: .num 0 :: .ptr ⟨0,0⟩ :: .num (x 1) :: .num (x 2) :: vs) rfl).2
  simpa [Offset.answer, WindowClient.empty] using call

#print axioms emptyOffset

set_option maxHeartbeats 12000000 in
run_meta do
  let env ← getEnv
  let apps := [`Window,`Offset,`WindowClient]
  checkScope env ([`StrongCall,`StrongLoop,`StrongSteps,`StrongRender,`StrongDiscover,`ScalarInputs] ++ apps)
  for m in env.header.moduleNames do
    if [`Theseus.Framework.ScalarInfer,`Theseus.Framework.ScalarFlow].contains m then
      throwError "unexpected template engine {m}"
  let blocked := [`Theseus.Applications,`Theseus.run,`Theseus.initial_sound,`Theseus.outcomes,
    ``Runs,``Mutable.Contract,``Scalar.implement,``Run.loop]
  checkParts env apps blocked []
  for (ns,other,extra) in [(`Args.Window,`Args.Offset,[``Mutable.take_succ_cell]),
      (`Args.Offset,`Args.Window,[``Run.decrease,``Discovery.dropPrevious])] do
    let root := ns ++ `correct
    let some (.thmInfo th) := env.checked.get.find? root | throwError "missing {root}"
    let proof := th.value.consumeMData
    unless th.type.isConstOf (ns ++ `spec) && proof.isAppOf ``Scalar.implementChecked do
      throwError "invalid implementation at {root}"
    let names := [`selected,`roles,`binding,`inferred,`answer,`layout,`allowed].map (ns ++ ·)
    checkPass env [root] (other :: `Args.WindowClient :: blocked) (extra ++ names ++
      [``Sample.program,``Pack.layout,``Pack.params,``bindAll,``Run.discover,``Scalar.atCell,
       ``Run.localInt,``Run.increase,``Run.branch,``Run.returnChecked,``Body.finish,``Discovery.natRank])
    logInfo m!"{root} checked against the physical argument order"
  checkPass env [``WindowClient.client,``WindowClient.allOrders,``WindowClient.nullCall]
    (`Args.Offset :: blocked) [``Window.correct,``Contract.reindex,``Pack.premises,
      ``Contract.call,``Contract.order]
  checkPass env [``emptyOffset] (`Args.Window :: blocked) [``Offset.correct]
  logInfo "checked indexed frame, all expression orders and both empty calls"

end ArgumentAudit
