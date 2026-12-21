import ReceiptProfiles
import ReuseCount
import Observers

/-! The retained implication is local to this changed parent. Its
    choices come from the literal receipt. Resolve the changed branch
    explicitly and check the independent observer in the same module. -/
noncomputable section
namespace Count.Replay
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework.Revalidate
open Pair.Edits (newCount)


def external := cpp_receipt% "count.json"

theorem accepted (a : Args) : Plan.Accepted ReceiptCases.count (prior a) external :=
  ⟨by decide,rfl,⟨rfl⟩⟩

theorem exchanged (a : Args) (ready : Ready a) :
    plan.readBack (plan.capture (world a Pair.editA)) external.ordinals =
      some (plan.resolve (world a Pair.editA),[]) ∧
    Iteration a Pair.editA edited ∧
    plan.resolve (world a Pair.editA) = (prior a).answer := by
  have old : Plan.Checked law (world a Pair.a) (prior a) := by
    refine ⟨fixed _ _,rfl,rfl,rfl,rfl,⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩,?_⟩
    intro facts
    have r : Ready a := facts
    refine Miss.mk ⟨rfl,rfl,rfl⟩ rfl ?_ (r.cursor.progress r.more)
      (r.count.afterMove a.c a.i) (r.bounds.skipped r.more) r.cursor.missFrame
    intro ne p other
    refine sequence (mid := a.m) ?_ (r.cursor.enter.advance r.more)
    exact choose (r.input.enter.compare (r.cursor.enter.read r.more r.input.enter)) (no ne) skip
  have current : Plan.Matches (world a Pair.editA) (prior a) :=
    ⟨fixed _ _,rfl,rfl,rfl⟩
  obtain ⟨ran,agrees,_,restored⟩ := old.exchange current (accepted a) ready
  have after : Miss a (prior a).answer := restored
  refine ⟨ran,?_,agrees⟩
  by_cases eq : a.x = a.y
  · simp only [Iteration,eq,↓reduceIte,true_and]
    have cursor := ready.cursor.afterCount ready.count
    refine ⟨?_,cursor.progress ready.more,ready.count.updated.afterMove a.c a.i,
      ready.bounds.found ready.more,ready.count.hitFrame ready.cursor⟩
    refine sequence (mid := increased a.m a.s a.n a.b) ?_ (cursor.enter.advance ready.more)
    refine choose (ready.input.enter.compare
      (ready.cursor.enter.read ready.more ready.input.enter)) (yes eq) ?_
    let c := ready.count.enter.enter
    exact scopeOne (c.assign (ready.bounds.safe ready.more)
      c.target c.read Eval.lit rfl (fun _ _ => rfl))
  · simp only [Iteration,eq,↓reduceIte,false_and,false_or]
    exact ⟨after.branch eq _ replacement,after.progress,after.count,after.bound,after.changes⟩

#print axioms exchanged
end Count.Replay

namespace Observers
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library

def siteA : Occurrence.At Pair.editA ⟨``Pair.editA,[0,0,0]⟩ Pair.Edits.getA.key
    Pair.Edits.getA.signature 2 (.expr a.expr) := by
  have sel : Selected a Pair.Edits.getA editedFieldA :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact sel.atReturn Pair.Edits.retained.2.1 _

theorem retainedA : GoalA Pair.editA Pair.Edits.getA.key := by
  have sel : Selected a Pair.Edits.getA editedFieldA :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m site n support _
  exact lift (valid := Accumulator.Ready m site n) (fun γ => support.read)
    (fun ready => sel.observe ready.direct rfl (loadA ready))
    (fun ready => ready.direct.runtime) (preserveA support)

#print axioms retainedA
end Observers
end
