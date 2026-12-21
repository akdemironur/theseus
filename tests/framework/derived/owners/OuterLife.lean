import OuterMap
import OuterRetire

/-! The same lifetime proof works with the old member or its transposed
    name. Only the input construction and its view map are left to check. -/
noncomputable section
namespace ProjectedScope.Outer
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework.Transport
open Accumulator Accumulator.Client Iris Iris.BI
local bi (IProp CppGF)

variable {old newName : String} {ok : Predicate} {p : Program} {a : Names} {plan : Plan}
  {γ : GName} {m : Memory} {k : Code} {vs : Stack} {n : Int} {spent : Nat}

theorem Preserves.leave (map : Preserves (rename old newName) ok)
    (support : ok m (Single.site plan.id))
    (change : Changes ((rename old newName).action.memory (Single.installed plan.id plan.start))
      m spent (fun j => j = (Single.site plan.id).member)) :
    Rule γ p (.live (.leave :: k) vs m) m (own γ (Single.site plan.id) n) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out.scopes = [{}] ∧
        out.blocks.size = m.blocks.size ∧ Reclaimed out⌝)) := by
  let d := rename old newName
  have moved := TransportSource.changes d.action change
  rw [d.involution] at moved
  obtain ⟨cs,eq⟩ := Single.normalize (map.back support) moved
  have mem := congrArg d.action.memory eq
  rw [d.involution] at mem
  subst m
  let out := {Single.removed plan.id spent with scopes := [{}]}
  have release : heap γ (Single.activation plan.id cs spent) ∗ own γ (Single.site plan.id) n ⊢
      |==> heap γ out := Batch.retire (fun _ _ v outside => (outside (Single.covered v)).elim)
  refine Rule.lift (exit := .fall) (out := d.action.memory out)
    (retire old newName plan.id cs spent) ?_
  rw [Action.heap_eq,Action.heap_eq]
  iintro H
  imod release $$ H with W
  imodintro
  iframe W
  ipureintro
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rw [Action.size,Action.size]
    rfl
  · intro j b found
    obtain ⟨oldBlock,prior,_⟩ := Action.origin found
    exact Single.empty (id := plan.id) (spent := spent) j oldBlock prior

def lifetime (map : Preserves (rename old newName) ok)
    (exec : Exec p (.seq [plan.declare a]) Single.before
      ((rename old newName).action.memory (Single.installed plan.id plan.start)))
    (checked : (checkBatch (Single.installed plan.id plan.start)
      (resources (Single.site plan.id) plan.start)).isSome) :
    Lifetime p a (view ok) plan 4 where
  site := Single.site plan.id
  installed := (rename old newName).action.memory (Single.installed plan.id plan.start)
  live := map.forward Single.live
  binding := binding _ plan
  slots := by rw [Action.size]; rfl
  declare := fun _ _ _ _ _ => issue _ exec checked
  leave := fun _ _ _ _ _ _ _ _ support change => map.leave (plan := plan) support change

end ProjectedScope.Outer
