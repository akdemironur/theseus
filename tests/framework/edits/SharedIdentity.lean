import LinkedShift
import ReuseReset
import Rejection
import Theseus.Framework.Dependencies

/-! Keep the independent copy and its consumers outside the original module.
The audit crosses the mapping and replay consumers in both directions. -/
noncomputable section
namespace SharedIdentity
open Theseus Theseus.Framework Theseus.Framework.Dependencies
open Theseus.Framework.Revalidate Theseus.Logic Theseus.Logic.Indexed Theseus.Library

namespace Copy
open ShiftTest (b destroy bOriginal)
open Iris Iris.BI
local bi (IProp CppGF)

theorem sourceB : Fact 1 Pair.b ⟨``Pair.b,[]⟩ bOriginal.key (.lookup destroy.call) :=
  declaration _ bOriginal ShiftTest.mapB.source (.inl rfl)

theorem toAB : b.Checked Pair.b Pair.clientAB destroy 0 1 3 15 := by
  have checked : b.Checked Pair.b Pair.ab destroy 0 1 3 15 :=
    ⟨⟨sourceB.binding,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,⟨.ptr .int,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  exact checked.link Pair.Bindings.combinedAB.link

theorem mappedB {m : Memory} {u : Unique.Site} {h : Unique.Holding}
    (γ : GName) (vs : Stack) (k : Code)
    (support : OwnerDestroy.Supports m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = TransportSource.entry u ∧
        Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) out⌝)) :=
  Transported.destroy toAB γ vs k support room

open OwnerReset OwnerReset.Replay OwnerDestroy

theorem reads (args : Args) :
    Fact 1 Pair.editB ⟨``Pair.editB,[0,0,1]⟩ reset.key
      (.replay (world args Pair.editB) (prior args)) :=
  ⟨rfl,⟨Pair.Edits.newReset,rfl,.stmt Source.branch,rfl⟩,rfl,
    .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))),fixed _ _,rfl,rfl,
    ⟨rfl,sourceB.refresh (q := Pair.editB) rfl⟩,⟨rfl,rfl⟩,⟨rfl,⟨rfl,rfl⟩⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem dispatch (args : Args) (mode : Theseus.Policy) (obj : Value)
    (k : Code) (vs : Stack) (next : State) :
    plan.resolve (world args Pair.editB) = (prior args).answer ∧
    (Step Pair.b mode (.live (.destroy dropB.call.key obj :: k) vs args.m) next ↔
     Step Pair.editB mode (.live (.destroy dropB.call.key obj :: k) vs args.m) next) := by
  have now := (reads args).matches
  have same : plan.capture (world args Pair.editB) = plan.capture (world args Pair.b) := now.reads
  have current := sourceB.refresh (q := Pair.editB) (congrArg Prod.fst same)
  exact ⟨plan.coverage same,sourceB.binding.destroyStep current mode obj k vs args.m next⟩

#print axioms sourceB
#print axioms toAB
#print axioms mappedB
#print axioms reads
#print axioms dispatch
end Copy

namespace Absence
open Pair Pair.Edits Pair.Rejection

/-- A contains the count occurrence, but no OwnerCell destructor. -/
theorem absent : Fact 1 a ⟨``Pair.a,[]⟩ oldCount.key (.lookup (Binding.read a dropB.key)) :=
  declaration _ oldCount (Binding.fresh _ _) (.inr rfl)

theorem initial : Fact 1 a ⟨``Pair.a,[1,1,0,0]⟩ oldCount.key
    (.replay (countWorld a) beforeJoin) :=
  ⟨rfl,⟨oldCount,rfl,_,rfl⟩,rfl,.inl ⟨rfl,rfl⟩,
    by simp [World.Settled,countWorld],rfl,rfl,⟨rfl,rfl⟩,⟨rfl,absent.binding⟩⟩

def joined := cpp_select% (select ab_declarations (.free "hit_count")
  (some "int (const int *&, const int *const &, int)"))

/-- The site and policy alone still validate in AB. -/
theorem focused : Fact 1 ab ⟨``Pair.ab,[1,1,0,0]⟩ oldCount.key
    (.replay (countWorld ab) saved) :=
  ⟨rfl,⟨joined,rfl,_,rfl⟩,rfl,.inl ⟨rfl,rfl⟩,
    by simp [World.Settled,countWorld],rfl,rfl,⟨rfl,rfl⟩,rfl⟩

/-- On this particular focus a specialized match would suffice to construct
the whole role. The last leaf still has to justify the old negative lookup. -/
theorem attach (ok : Plan.Matches (countWorld ab) beforeJoin) :
    Fact 1 ab ⟨``Pair.ab,[1,1,0,0]⟩ oldCount.key (.replay (countWorld ab) beforeJoin) := by
  refine ⟨rfl,focused.origin,rfl,.inl ⟨rfl,rfl⟩,ok.sealed,ok.binds,ok.subst,?_⟩
  rw [← ok.reads]
  exact ⟨⟨rfl,rfl⟩,rfl,Binding.fresh _ _⟩

theorem reject :
    ¬ Fact 1 ab ⟨``Pair.ab,[1,1,0,0]⟩ oldCount.key (.replay (countWorld ab) beforeJoin) := by
  intro attempted
  have same := attempted.matches.reads.trans initial.matches.reads.symm
  have bad := congrArg (fun x : Option Focus × Binding.Read => x.2.functions.length) same
  change 1 = 0 at bad
  cases bad

theorem negativeLookup :
    Plan.Matches (countWorld ab) saved ∧
    (Binding.read a dropB.key).functions = [] ∧
    (Binding.read ab dropB.key).functions.length = 1 ∧
    ¬ Plan.Matches (countWorld ab) beforeJoin :=
  ⟨focused.matches,rfl,rfl,fun h => reject (attach h)⟩

#print axioms initial
#print axioms focused
#print axioms attach
#print axioms reject
#print axioms negativeLookup
end Absence
end SharedIdentity
