import EqualProvider
import AccumulatorLifetime

/-! Reuse the single-field cleanup after a fresh capacity initialization.
The expression in the selected constructor must compute the encoded value.
Its two parameter slots are retired before publication. -/
noncomputable section
namespace Accumulator.Client.Capacity
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
open Single Equal
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {i j : Info} {e : Expr} {n : Int}

theorem initialized (n : Int) {id : String}
    (literal : Theseus.literal j 10 = .num 10)
    (read : Eval p e m (.num n) m) (bound : Bound n)
    (order : binaryCode i "-" (.lit j 10) e =
      [.eval (.lit j 10),.eval e,.binary i "-" false])
    (flat : callTree? (.binary i "-" (.lit j 10) e) = none)
    (ordinary : Scalar.region? p i "-" (.lit j 10) e = none) (ty : i.ty = .int)
    (plan : ∀ k vs, evalField none ⟨id,.int,false⟩ (.binary i "-" (.lit j 10) e) k vs m =
      .live (.eval (.binary i "-" (.lit j 10) e) :: .initField i none ⟨id,.int,false⟩ :: k) vs m)
    (ok : Construction.initResult m ⟨id,.int,false⟩ (.num (remaining n)) =
      .ok (Construction.initialized m ⟨id,.int,false⟩ (.num (remaining n)))) :
    Exec p (.seq [.fieldInit ⟨id,.int,false⟩ (.binary i "-" (.lit j 10) e),.block []]) m
      (Construction.initialized m ⟨id,.int,false⟩ (.num (remaining n))) := by
  have sub : integerOp i.ty "-" 10 n = .ok (.num (remaining n)) := by
    rw [ty]
    exact arithmetic_int (by unfold Fits; unfold Bound at bound; omega)
  have value := methodBinary (methodLiteral literal) read order flat ordinary rfl rfl sub
  apply Construction.sequence
  cases owner : fieldOwner m none with
  | error fault => simp [Construction.initResult,owner,Bind.bind,Except.bind] at ok
  | ok obj =>
    simp only [Construction.initResult,owner,Bind.bind,Except.bind] at ok
    exact .cons (Exec.intField value plan owner ok) (.cons Construction.empty .nil)

variable {plan : Plan} {a : Names} {γ : GName} {k : Code} {vs : Stack}

theorem issue
    (exec : Exec p (.seq [plan.declare a]) before (installed plan.id (remaining plan.start)))
    (checked : (checkBatch (installed plan.id (remaining plan.start))
      (resources (site plan.id) (remaining plan.start))).isSome) :
    Rule γ p (.live (.exec (.seq [plan.declare a]) :: k) vs before) before iprop(emp) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧
        out = installed plan.id (remaining plan.start)⌝ ∗ view.own γ (site plan.id) plan.start)) := by
  have unique : ((resources (site plan.id) (remaining plan.start)).map Prod.fst).Nodup := by
    change ([ownerKey 1,ownerKey 2,cellKey ⟨2,0⟩] : List Key).Nodup
    decide
  have fresh := issue_checked (γ := γ) unique checked
  have enter : heap γ before ⊢ heap γ {} := heap.transport (fun _ _ h => h) rfl
  refine Rule.lift (exit := .fall) (out := installed plan.id (remaining plan.start)) (exec k vs) ?_
  iintro ⟨W,-⟩
  ihave W := enter $$ W
  imod fresh $$ W with ⟨W,H⟩
  imodintro
  dsimp only [view,own]
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

def lifetime
    (exec : Exec p (.seq [plan.declare a]) before (installed plan.id (remaining plan.start)))
    (checked : (checkBatch (installed plan.id (remaining plan.start))
      (resources (site plan.id) (remaining plan.start))).isSome) :
    Lifetime p a view plan 4 where
  site := site plan.id
  installed := installed plan.id (remaining plan.start)
  live := live
  binding := localBinding
  slots := rfl
  declare := fun _ _ _ _ _ => issue exec checked
  leave := fun _ _ _ _ n _ _ _ support change =>
    Single.leave (n := remaining n) (start := remaining plan.start) support change

#print axioms initialized
#print axioms issue
#print axioms lifetime
end Accumulator.Client.Capacity
