import Sibling
import ReceiptProfiles
import ReuseCount

/-! Recheck the count node after the sibling selects a different key value.
The three native sites and two policy reads still agree. -/
namespace Sibling.CountEdit
open Theseus Framework Framework.Revalidate Logic Logic.Indexed Count Count.Replay
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def tape := cpp_receipt% "count.json"

def Rebuilt (a : Args) : Prop :=
  plan.readBack (plan.capture (world a Pair.editA)) tape.ordinals =
    some (plan.resolve (world a Pair.editA),[]) ∧
  Iteration a Pair.editA edited ∧ plan.resolve (world a Pair.editA) = (prior a).answer

theorem parent (a b : Args) (origin : Ready a) (live : Ready b) (neq : a.y ≠ b.y) :
    (∃ x : Args, Rebuilt x ∧ x = b ∧
      plan.capture (world x Pair.editA) = (prior a).inputs ∧
      ¬ Plan.Matches (world x Pair.editA) (prior a)) ∧
    (Plan.Matches (world a Pair.editA) (prior a) ∧ Ready a) := by
  have finish (x : Args) (ready : Ready x) (old : Plan.Checked law (world x Pair.a) (prior x)) :
      Rebuilt x := by
    have current : Plan.Matches (world x Pair.editA) (prior x) := ⟨fixed _ _,rfl,rfl,rfl⟩
    have accepted : Plan.Accepted ReceiptCases.count (prior x) tape := ⟨by decide,rfl,⟨rfl⟩⟩
    obtain ⟨ran,agrees,_,restored⟩ := old.exchange current accepted ready
    have after : Miss x (prior x).answer := restored
    refine ⟨ran,?_,agrees⟩
    by_cases eq : x.x = x.y
    · simp only [Iteration,eq,↓reduceIte,true_and]
      have cursor := ready.cursor.afterCount ready.count
      refine ⟨?_,cursor.progress ready.more,ready.count.updated.afterMove x.c x.i,
        ready.bounds.found ready.more,ready.count.hitFrame ready.cursor⟩
      refine sequence (mid := increased x.m x.s x.n x.b) ?_ (cursor.enter.advance ready.more)
      refine choose (ready.input.enter.compare
        (ready.cursor.enter.read ready.more ready.input.enter)) (yes eq) ?_
      let c := ready.count.enter.enter
      exact scopeOne (c.assign (ready.bounds.safe ready.more)
        c.target c.read Eval.lit rfl (fun _ _ => rfl))
    · simp only [Iteration,eq,↓reduceIte,false_and,false_or]
      exact ⟨after.branch eq _ replacement,after.progress,after.count,after.bound,after.changes⟩
  refine' ⟨⟨_,finish _ _ _,_⟩,_⟩
  run_tac exercise "count.dag.json" ``Ready
  · exact ⟨rfl,rfl,fun stale => neq (congrArg Args.y stale.binds.symm)⟩
  · exact ⟨⟨fixed _ _,rfl,rfl,rfl⟩,origin⟩

#print axioms parent
end Sibling.CountEdit
