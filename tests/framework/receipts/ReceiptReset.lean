import ReceiptProfiles
import ReuseReset
import Observers

/-! The retained implication is local to this changed parent. Its
    choices come from the literal receipt. Resolve the changed branch
    explicitly and check the independent observer in the same module. -/
noncomputable section
namespace OwnerReset.Replay
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library OwnerDestroy
open Theseus.Framework.Revalidate
open Iris Iris.BI
local bi (IProp CppGF)


def external := cpp_receipt% "reset.json"

theorem accepted (a : Args) : Plan.Accepted ReceiptCases.reset (prior a) external :=
  ⟨by decide,rfl,⟨rfl⟩⟩

theorem exchanged (a : Args) (support : inputs a) :
    plan.readBack (plan.capture (world a Pair.editB)) external.ordinals =
      some (plan.resolve (world a Pair.editB),[]) ∧
    Parent a Pair.editB 3 ∧
    plan.resolve (world a Pair.editB) = (prior a).answer := by
  have old : Plan.Checked law (world a Pair.b) (prior a) := by
    refine ⟨fixed _ _,rfl,rfl,rfl,rfl,⟨trivial,rfl,trivial,rfl,rfl,rfl⟩,?_⟩
    intro facts
    have sup : Supports a.m a.s (Unique.targetOf a.x) := facts
    refine Retained.mk rfl rfl ?_
    intro p ss src layout pos lookup γ i order stack vs k args ordinary room
    change a.m.blocks.size + 7 ≤ 2^31 at room
    have dtor : dropB.In p 0 1 := ⟨src.layout,layout,pos,lookup⟩
    apply Replace.liftReplacement (y := none) sup trivial
    intro h
    let q := Unique.targetOf a.x
    dsimp only [word,prior]
    rw [← event a.m a.s q]
    have localRoom : (inside a.m a.s).blocks.size + 4 ≤ 2^31 := by rw [depth]; omega
    have later := retiring h
    have spare : (adopted (cleared a.m a.s q) q).blocks.size + 1 ≤ 2^31 := by
      rw [adopted_size,cleared_size]; omega
    refine (enter src h args ordinary (by omega)).trans ?_
    refine (reserve h (by omega)).trans ?_
    refine (construct src (by rw [depth]; omega) (Method.runtime h.field.runtime) localRoom).trans ?_
    refine (writeField h _ _).trans (returning.trans ((queued later).trans ?_))
    refine (Nested.enter dtor later spare).trans (w := []) ?_
    refine (Nested.body later _ _).trans ((Nested.teardown later).trans ?_)
    exact (expired (held h) later.retired).trans (finish h ss)
  have current : Plan.Matches (world a Pair.editB) (prior a) := ⟨fixed _ _,rfl,rfl,rfl⟩
  obtain ⟨ran,agrees,_,restored⟩ := old.exchange current (accepted a) support
  have after : Retained a (prior a).answer := restored
  refine ⟨ran,⟨after.apply edited rfl rfl (destructor current),?_⟩,agrees⟩
  intro j n target null γ i order stack vs k args ordinary room
  apply Replace.liftReplacement (y := some (j,n)) support target
  intro h
  refine (Replace.enter edited h target null args ordinary (by omega)).trans ?_
  rw [Replace.revised edited (Source.info "31:5" .void) "30:20" "31:12" "32:5" "32:11" rfl]
  refine (Replace.capture h "30:20" room _ _).trans ?_
  refine (Replace.dropSaved h "31:12" _ _ _).trans ?_
  exact (Replace.assign (u := Replace.localPtr (Unique.targetOf a.x)) h
    (by change "d5" ≠ "this"; decide) (by change "d5" ≠ "d3"; decide)
    "32:5" "32:11" _ _).trans Replace.newExit

#print axioms exchanged
end OwnerReset.Replay

namespace Observers
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library

def siteB : Occurrence.At Pair.editB ⟨``Pair.editB,[0,0,0]⟩ Pair.Edits.getB.key
    Pair.Edits.getB.signature 2 (.expr b.expr) := by
  have sel : Selected b Pair.Edits.getB editedFieldB :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact sel.atReturn Pair.Edits.retained.2.2.2.1 _

theorem retainedB : GoalB Pair.editB Pair.Edits.getB.key := by
  have sel : Selected b Pair.Edits.getB editedFieldB :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m s h support
  exact lift (valid := OwnerDestroy.Ready m s (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => sel.observe (directB ready) rfl (loadB ready))
    (fun ready => ready.field.runtime) (preserveB support)

#print axioms retainedB
end Observers
end
