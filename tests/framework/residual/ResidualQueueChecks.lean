import ResidualQueueLink
import tests.framework.AuditParts

namespace ResidualCases.QueueTable
open Theseus Logic Logic.Indexed Framework Framework.Residual Library Library.Queue

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Swap both refusal and both success rows across the two methods. This
    preserves row kind, length and all four integer literals. -/
def crossed : List Row :=
  match queueRows with
  | [a,b,c,d,e,f,g,h] => [a,f,c,h,e,b,g,d]
  | _ => []

private def tag : Option (List State) → Option (String × Int)
  | some [.live (.eval (.lit i n) :: .jump .ret :: _) _ _] => some (i.atLoc,n)
  | some [.live (.exec (.ret (some (.lit i n))) :: .leave :: _) _ _] => some (i.atLoc,n)
  | _ => none

private def mislabelled (a b : Option (List State)) : Bool :=
  match tag a, tag b with
  | some (i,x), some (j,y) => i != j && x == y
  | _,_ => false

private theorem distinct {a b} (h : mislabelled a b = true) : a ≠ b := by
  intro eq
  subst b
  unfold mislabelled at h
  cases e : tag a <;> simp [e] at h

theorem shifted (k : Code) (vs : Stack) (m : Memory) :
    [1,3,5,7].all (fun i => mislabelled (resumeAt queueRows i k vs m)
      (resumeAt crossed i k vs m)) = true := rfl

theorem rejected {p : Program} (link : Header.Linked library p) (k : Code) (vs : Stack) (m : Memory) :
    crossed.length = queueRows.length ∧
    (∀ i ∈ [1,3,5,7], interpret p queueSites i k vs m ≠ resumeAt crossed i k vs m) ∧
    specialize p queueSites ≠ some crossed := by
  have diff : ∀ i ∈ [1,3,5,7], interpret p queueSites i k vs m ≠ resumeAt crossed i k vs m := by
    intro i mem
    rw [sound (linkedRows link queueBuilt)]
    exact distinct (List.all_eq_true.mp (shifted k vs m) i mem)
  exact ⟨rfl,diff,fun bad => diff 1 (by simp) (sound bad 1 k vs m)⟩

/-- The two identical skip actions really are observationally equivalent.
    Their source locations in the selector must still be checked. -/
theorem coincide (k : Code) (vs : Stack) (m : Memory) :
    resumeAt queueRows 2 k vs m = resumeAt queueRows 6 k vs m ∧
    queueSites[2]? ≠ queueSites[6]? := by
  refine ⟨rfl,fun eq => ?_⟩
  have pos := congrArg (fun q => q.map Residual.Site.position) eq
  exact (by decide : (1 : Nat) ≠ 2) (show 1 = 2 from Option.some.inj pos)

#print axioms shifted
#print axioms rejected
#print axioms coincide

open Lean Theseus.Tests
set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let roots := [``interpretedPair,``sharedPair,``residualPair]
  let methods := [``directControls,``normalizedControls,``compiledControls]
  let block := [`Theseus.run,`Theseus.initial_sound,`Theseus.Applications,`Lean.ofReduceBool,
    `Lean.ofReduceNat,`Lean.trustCompiler,`ResidualCases.QueueRefusal,``Normalize.prepare,
    ``push_full,``pop_empty,``push_success,``pop_success,``push_certified,``pop_certified,
    ``Queue.implementation,``Queue.certified]
  let paths := [``controls,``quartet,``emit,``Realizes,``linkedStatement,``selected,``Residual.transition,
    ``Revalidate.focus,``Method.enter,``Method.leave,``To.choose,``beginCall,``leaveCall,
    ``Inside.full,``Inside.empty,``Inside.fillCell,``Inside.increase,``Inside.copy,``Inside.advance,
    ``Inside.decrease,``Edges.accept,``Edges.passGuard,``Edges.refuse,``pushFull,``popEmpty,
    ``pushSuccess,``popSuccess,``pushRule,``popRule,``push_changes,``pop_changes,
    ``push_update,``pop_update,``install,``construct_certified,``size_certified,``destroy_certified]
  let targets := [``ClientA.caller,``ClientB.caller,``linkA,``linkB,``clients]
  let plain := [``interpret,``interpreterDriver,``linkedDirect,``direct]
  let table := [``specialize,``resumeAt,``residualDriver,``linkedRows,``queueBuilt,``queueRows,``atSite]
  let some (.thmInfo baseline) := env.checked.get.find? ``directControls | throwError "missing baseline"
  for root in roots, method in methods do
    let some (.thmInfo app) := env.checked.get.find? root | throwError "missing {root}"
    let some (.thmInfo driver) := env.checked.get.find? method | throwError "missing {method}"
    let .app _ (.lam arg _ _ .implicit) := app.value | throwError "wrong binder at {root}"
    let expected := mkLambda arg .implicit (mkConst ``Program) (mkApp (mkConst method) (mkBVar 0))
    unless app.type.equal (mkConst ``Both) && driver.type.equal baseline.type &&
        app.value.equal (mkApp (mkConst ``clients) expected) do
      throwError "unexpected driver, signature or client instantiation at {root}"
    let active := root == ``residualPair
    let avoid := block ++ roots.erase root ++ methods.erase method ++ (if active then plain else table)
    checkPass env [root] avoid ([method] ++ paths ++ targets ++ (if active then table else plain))
    logInfo m!"{root} passed through {method}"
  checkPass env [``clients] (block ++ roots ++ methods ++ plain ++ table) targets
  checkPass env [``rejected,``coincide] (block ++ roots ++ methods) [``crossed,``shifted,``sound]
  checkParts env [`ResidualDispatch,`ResidualCalls,`ResidualQueueLink] block (roots ++ methods ++ paths)

end ResidualCases.QueueTable
