import ReplacementLink
import Theseus.Library.Unique.Witness

/-! Only the reachability direction and the concrete counterexamples
    require the independent execution witness. -/
noncomputable section
namespace Theseus.Tests.Replacement
open Logic Library.Unique Framework.Automatic Applications.Owning Iris Iris.BI
local bi (IProp CppGF)

theorem exactResult (o : Outcome) : OutcomeOf programB o ↔ o = .normal 20 :=
  ⟨verified.only,fun eq => eq.symm ▸ witnessB⟩

theorem reached : RollbackTrace.Walk programB .all (initial programB) word (.final (.normal 20)) := by
  obtain ⟨_,path,stop⟩ := witnessB
  cases stop
  obtain ⟨v,walk⟩ := Logic.observed path
  exact (linked.walk walk).2 ▸ walk

theorem wrongReceipt {w : Word} (different : w ≠ word) : ¬ Receipt programB 20 w 42 :=
  fun h => different (h.walk reached).2.symm

theorem reordered : ¬ Receipt programB 20 (entry b ++ entry c ++ entry a) 42 :=
  wrongReceipt (by decide)

theorem forgotten : ¬ Receipt programB 20 (entry b ++ entry a) 42 :=
  wrongReceipt (by decide)

theorem staleGeneration : ¬ Receipt programB 20
    ([.entered ⟨c.loc,1,dtorName⟩] ++ entry b ++ entry a) 42 :=
  wrongReceipt (by decide)

theorem noHandler : ¬ Caller.Entry programB [.attempt (.block (f.bodyB 10 20 22)) []] := by
  intro bad
  have actual : Caller.EntryB programB f 10 20 22 := entryB
  unfold Caller.EntryB Caller.Entry at actual
  unfold Caller.Entry at bad
  cases actual.symm.trans bad

/-- The second assignment must put the replacement asset in a. This
    control preserves the lexical sites and the private-slot budget. -/
theorem assignment {p : Program} {V : View} (spec : Spec p V) :
    Command (interface V) p (ready 10 20) 18 (f.assign 10 f.a f.b) (moved 20) 5 := by
  fail_if_success
    have : Command (interface V) p (ready 10 20) 18 (f.assign 10 f.a f.b)
        [⟨b,none⟩,⟨a,none⟩] 5 := by cpp_automatic_run
  fail_if_success
    have : Command (interface V) p (ready 10 20) 18 (f.assign 10 f.a f.b)
        [⟨b,some (15,20)⟩,⟨a,some (15,20)⟩] 5 := by cpp_automatic_run
  cpp_automatic_run

theorem noCopy (V : View) (γ : GName) :
    V.own γ a (some (15,20)) ∗ V.own γ b (some (15,20)) ⊢ False := by
  unfold View.own
  iintro ⟨⟨-,X⟩,-,Y⟩
  iapply asset.exclusive $$ [$X $Y]

/-- The dropped-asset ledger is impossible in any committed state,
    independently of what the operation resolver accepts. -/
theorem noLoss {m : Memory} {y : Int} (after : Committed y m)
    (V : View) (rest : List Scope) :
    ¬ Frame (interface V) [⟨b,none⟩,⟨a,none⟩] rest 23 m := by
  intro frame
  exact after.2.1.absent (gone frame (by decide) (by
    simp [Ledger.owns,interface,Item.owns,Site.ownsBlock,a,b,targetOf]))

/-- A nonempty actual path supplies the committed and pre-throw cuts. -/
theorem actualCuts :
    ∃ assigned final : Memory,
      (∀ (V : View) rest, ¬ Frame (interface V) [⟨b,none⟩,⟨a,none⟩] rest 23 assigned) ∧
      assigned.load (.loc ⟨5,0⟩) = .error (.ub "object outside its lifetime") ∧
      assigned.load (.loc ⟨15,0⟩) = .ok (.num 20) ∧
      final.load (.loc ⟨15,0⟩) = .ok (.num 20) ∧
      ¬ Target final (some 5) ∧ ¬ Target final (some 31) := by
  obtain ⟨_,_,final,_,⟨assigned,h⟩,_,_,done⟩ := allPaths reached
  exact ⟨assigned,final,noLoss h,by
      simp [Memory.load,Memory.element,Memory.storageAt,h.1],
    h.2.2,done.1.2.2,fun stale => stale.absent done.1.1,fun leak => leak.absent done.2.1⟩

#print axioms exactResult
#print axioms reached
#print axioms wrongReceipt
#print axioms reordered
#print axioms forgotten
#print axioms staleGeneration
#print axioms noHandler
#print axioms assignment
#print axioms noCopy
#print axioms noLoss
#print axioms actualCuts
end Theseus.Tests.Replacement
