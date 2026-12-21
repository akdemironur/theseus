import CommandCost
import LinkedShift
import ReuseReset
import Rejection

/-! One destructor read feeds both the link and the edited dispatch.
    Count the producer once and isolate the two failures. -/
namespace BindingPrice
open Theseus Theseus.Framework Theseus.Framework.Revalidate
open ShiftTest (b destroy bOriginal)
open OwnerReset OwnerReset.Replay OwnerDestroy

cost_theorem origin : Binding.Holds Pair.b destroy.call := Binding.fresh _ _

cost_theorem mapped : b.Checked Pair.b Pair.clientAB destroy 0 1 3 15 := by
  have checked : b.Checked Pair.b Pair.ab destroy 0 1 3 15 :=
    ⟨⟨origin,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,⟨.ptr .int,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  exact checked.link Pair.Bindings.combinedAB.link

cost_theorem capture : ∀ a : Args, Plan.Matches (world a Pair.editB) (prior a) := by
  intro a
  exact ⟨fixed _ _,rfl,rfl,rfl⟩

cost_theorem dispatch : ∀ (a : Args) (mode : Theseus.Policy) (obj : Value)
    (k : Code) (vs : Stack) (next : State),
    plan.resolve (world a Pair.editB) = (prior a).answer ∧
    (Step Pair.b mode (.live (.destroy dropB.call.key obj :: k) vs a.m) next ↔
     Step Pair.editB mode (.live (.destroy dropB.call.key obj :: k) vs a.m) next) := by
  intro a mode obj k vs next
  have same : plan.capture (world a Pair.editB) = plan.capture (world a Pair.b) := (capture a).reads
  have eq : Binding.read Pair.editB destroy.call.key = destroy.call :=
    (congrArg Prod.fst same).trans origin.exactRead
  have current : Binding.Holds Pair.editB destroy.call :=
    ⟨congrArg Binding.Read.functions eq,congrArg Binding.Read.constant eq⟩
  exact ⟨plan.coverage same,origin.destroyStep current mode obj k vs a.m next⟩

cost_theorem rejectMap : ¬ Transport.Realization b.action Pair.Rejection.leaky Pair.ab destroy := by
  intro bad
  have same := bad.source.exactRead.trans origin.exactRead.symm
  have changed := congrArg (fun row => row.functions.head?.map Func.body) same
  change some Stmt.skip = some bOriginal.fn.body at changed
  cases changed

cost_theorem rejectReplay : ∀ a : Args, ¬ Plan.Matches (world a Pair.Rejection.leaky) (prior a) := by
  intro a bad
  have eq : Binding.read Pair.Rejection.leaky destroy.call.key = destroy.call :=
    (congrArg Prod.fst bad.reads).trans origin.exactRead
  have now : Binding.Holds Pair.Rejection.leaky destroy.call :=
    ⟨congrArg Binding.Read.functions eq,congrArg Binding.Read.constant eq⟩
  have changed := congrArg (fun fn => fn.map Func.body) now.first
  change some Stmt.skip = some dropB.fn.body at changed
  cases changed

#print axioms origin
#print axioms mapped
#print axioms capture
#print axioms dispatch
#print axioms rejectMap
#print axioms rejectReplay
end BindingPrice
