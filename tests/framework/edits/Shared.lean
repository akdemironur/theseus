import LinkedShift
import ReuseChecks
import Theseus.Framework.Dependencies

/-! The two imported shifts and both replay plans. The binding at B's
destructor definition is shared. The links, current read comparisons and
negative controls use independent proof paths. -/
noncomputable section
namespace Shared
open Theseus Theseus.Framework Theseus.Framework.Dependencies
open Theseus.Framework.Revalidate Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open ShiftTest (a b advance destroy aOriginal bOriginal)
open Iris Iris.BI
local bi (IProp CppGF)

theorem sourceA : Fact 1 Pair.a ⟨``Pair.a,[]⟩ aOriginal.key (.lookup advance.call) :=
  declaration _ aOriginal ShiftTest.mapA.source (.inl rfl)

theorem sourceB : Fact 1 Pair.b ⟨``Pair.b,[]⟩ bOriginal.key (.lookup destroy.call) :=
  declaration _ bOriginal ShiftTest.mapB.source (.inl rfl)

/-- Only the source read comes from the certificate. Both sides of the
field map, positions, shifted body and linked target remain checked. -/
theorem toBA : a.Checked Pair.a Pair.clientBA advance 0 1 1 6 := by
  have checked : a.Checked Pair.a Pair.ba advance 0 1 1 6 :=
    ⟨⟨sourceA.binding,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,⟨.int,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  exact checked.link Pair.Bindings.combinedBA.link

theorem toAB : b.Checked Pair.b Pair.clientAB destroy 0 1 3 15 := by
  have checked : b.Checked Pair.b Pair.ab destroy 0 1 3 15 :=
    ⟨⟨sourceB.binding,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,⟨.ptr .int,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  exact checked.link Pair.Bindings.combinedAB.link

theorem mappedA {m : Memory} {s : Accumulator.Site} {n : Int}
    (γ : GName) (vs : Stack) (k : Code)
    (support : Accumulator.Supports m s) (range : Accumulator.Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientBA (.live (.invoke LinkedShift.advanceSite ShiftTest.aShifted.key [0] :: k)
      (.ptr s.loc :: vs) (a.action.memory m)) (a.action.memory m)
      (Accumulator.own γ s n) k vs
      (Accumulator.result TransportSource.viewA γ (a.action.memory m) s (Accumulator.next n)
        (Accumulator.response n) (fun j => n ≠ 10 ∧ j = s.member)) :=
  Transported.advance toBA γ _ vs k support range ordinary room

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

namespace A
open Count Count.Replay

theorem reads (args : Args) :
    Fact 1 Pair.editA ⟨``Pair.editA,[1,1,0,0]⟩ selected.key
      (.replay (world args Pair.editA) (prior args)) :=
  ⟨rfl,⟨Pair.Edits.newCount,rfl,.expr compareExpr,rfl⟩,rfl,.inl (.inl ⟨rfl,rfl⟩),
    fixed _ _,rfl,rfl,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩,rfl,rfl⟩

/-- Same receipt and typed law as the count parent. Reconstruct the
miss branch and its counter frame under the edited selection. -/
theorem missCase (args : Args) (ready : Ready args) :
    plan.resolve (world args Pair.editA) = (prior args).answer ∧
    Miss args (plan.resolve (world args Pair.editA)) := by
  have old : Plan.Checked law (world args Pair.a) (prior args) := by
    refine ⟨fixed _ _,rfl,rfl,rfl,rfl,⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩,?_⟩
    intro facts
    have r : Ready args := facts
    refine Miss.mk ⟨rfl,rfl,rfl⟩ rfl ?_ (r.cursor.progress r.more)
      (r.count.afterMove args.c args.i) (r.bounds.skipped r.more) r.cursor.missFrame
    intro ne p other
    refine sequence (mid := args.m) ?_ (r.cursor.enter.advance r.more)
    exact choose (r.input.enter.compare (r.cursor.enter.read r.more r.input.enter)) (no ne) skip
  obtain ⟨same,_,after⟩ := old.reconstruct (reads args).matches ready
  exact ⟨same,after⟩

theorem rejectPolicy (args : Args) :
    let best := {Count.Replay.comparison with priority := 100, cost := 1}
    let cfg := {policy with rules := best :: policy.rules, fuel := 4}
    let changed := {world args Pair.editA with policy := cfg}
    ¬ Fact 1 Pair.editA ⟨``Pair.editA,[1,1,0,0]⟩ selected.key (.replay changed (prior args)) := by
  intro best cfg changed bad
  have mismatch : 4 = 3 := congrArg (fun x : plan.Inputs => x.2.2.2.rules.length) bad.matches.reads
  cases mismatch

theorem rejectHit (args : Args) :
    ¬ Fact 1 Pair.editA ⟨``Pair.editA,[1,1,0,1]⟩ selected.key
      (.replay (world args Pair.editA) (prior args)) := by
  intro bad
  have wrong := bad.evidence.2.1
  simp [Uses,plan,atNode] at wrong
end A

namespace B
open OwnerReset OwnerReset.Replay OwnerDestroy

theorem reads (args : Args) :
    Fact 1 Pair.editB ⟨``Pair.editB,[0,0,1]⟩ reset.key
      (.replay (world args Pair.editB) (prior args)) :=
  ⟨rfl,⟨Pair.Edits.newReset,rfl,.stmt Source.branch,rfl⟩,rfl,
    .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))),fixed _ _,rfl,rfl,
    ⟨rfl,sourceB.refresh (q := Pair.editB) rfl⟩,⟨rfl,rfl⟩,⟨rfl,⟨rfl,rfl⟩⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

/-- Full plan equality plus a machine-level application of the retained
destructor read, under any continuation and the current memory. -/
theorem dispatch (args : Args) (mode : Theseus.Policy) (obj : Value)
    (k : Code) (vs : Stack) (next : State) :
    plan.resolve (world args Pair.editB) = (prior args).answer ∧
    (Step Pair.b mode (.live (.destroy dropB.call.key obj :: k) vs args.m) next ↔
     Step Pair.editB mode (.live (.destroy dropB.call.key obj :: k) vs args.m) next) := by
  have now := (reads args).matches
  have same : plan.capture (world args Pair.editB) = plan.capture (world args Pair.b) := now.reads
  have current := sourceB.refresh (q := Pair.editB) (congrArg Prod.fst same)
  exact ⟨plan.coverage same,sourceB.binding.destroyStep current mode obj k vs args.m next⟩

/-- Check the original null branch under its exact law, then supply
the edited positions and the current destructor read to the rebuilt arm.
The public judgment includes the seven slots and destructor event. -/
theorem teardown (args : Args) (support : inputs args) :
    Transfer args Pair.editB none 7 (word args.m) ∧
    plan.resolve (world args Pair.editB) = (prior args).answer := by
  have checked : Plan.Checked law (world args Pair.b) (prior args) := by
    refine ⟨fixed _ _,rfl,rfl,rfl,rfl,⟨trivial,rfl,trivial,rfl,rfl,rfl⟩,?_⟩
    intro facts
    have sup : Supports args.m args.s (Unique.targetOf args.x) := facts
    refine Retained.mk rfl rfl ?_
    intro p ss src layout pos lookup γ i order stack vs k gather ordinary room
    change args.m.blocks.size + 7 ≤ 2^31 at room
    have dtor : dropB.In p 0 1 := ⟨src.layout,layout,pos,lookup⟩
    apply Replace.liftReplacement (y := none) sup trivial
    intro h
    let q := Unique.targetOf args.x
    dsimp only [word,prior]
    rw [← event args.m args.s q]
    have space : (inside args.m args.s).blocks.size + 4 ≤ 2^31 := by rw [depth]; omega
    have later := retiring h
    have spare : (adopted (cleared args.m args.s q) q).blocks.size + 1 ≤ 2^31 := by
      rw [adopted_size,cleared_size]; omega
    refine (enter src h gather ordinary (by omega)).trans ?_
    refine (reserve h (by omega)).trans ?_
    refine (construct src (by rw [depth]; omega) (Method.runtime h.field.runtime) space).trans ?_
    refine (writeField h _ _).trans (returning.trans ((queued later).trans ?_))
    refine (Nested.enter dtor later spare).trans (w := []) ?_
    refine (Nested.body later _ _).trans ((Nested.teardown later).trans ?_)
    exact (expired (held h) later.retired).trans (finish h ss)
  have now := (reads args).matches
  obtain ⟨same,_,proof⟩ := checked.reconstruct now support
  have retained : Retained args (plan.resolve (world args Pair.editB)) := proof
  refine ⟨retained.apply edited rfl rfl ?_,same⟩
  rw [retained.lookup]
  exact sourceB.refresh (q := Pair.editB) (congrArg Prod.fst now.reads)

theorem exampleNull : Transfer actual Pair.editB none 7 (word store) :=
  (teardown actual support).1

theorem rejectMatches (args : Args) :
    ¬ Plan.Matches (world args Pair.Rejection.leaky) (prior args) := by
  intro bad
  have now := sourceB.refresh (q := Pair.Rejection.leaky) (congrArg Prod.fst bad.reads)
  have changed := congrArg (fun fn => fn.map Func.body) now.first
  change some Stmt.skip = some dropB.fn.body at changed
  cases changed

theorem rejectReplay (args : Args) :
    ¬ Fact 1 Pair.Rejection.leaky ⟨``Pair.Rejection.leaky,[0,0,1]⟩ reset.key
      (.replay (world args Pair.Rejection.leaky) (prior args)) :=
  fun bad => rejectMatches args bad.matches
end B

theorem rejectMap :
    ¬ Transport.Realization b.action Pair.Rejection.leaky Pair.ab destroy := by
  intro bad
  have same := bad.source.exactRead.trans sourceB.binding.exactRead.symm
  have changed := congrArg (fun row => row.functions.head?.map Func.body) same
  change some Stmt.skip = some bOriginal.fn.body at changed
  cases changed

theorem lostAbsence :
    let missing := Binding.read Pair.a bOriginal.key
    Pair.a.funcs.find? (·.name == bOriginal.key) = none ∧
    ¬ Fact 1 Pair.ab ⟨``Pair.ab,[]⟩ aOriginal.key (.lookup missing) := by
  intro missing
  have old := declaration ``Pair.a aOriginal (Binding.fresh Pair.a bOriginal.key) (.inr rfl)
  refine ⟨(old.absent rfl).1,?_⟩
  intro bad
  have present := (bad.absent rfl).1
  have mismatch := congrArg Option.isSome present
  change true = false at mismatch
  cases mismatch

#print axioms mappedA
#print axioms mappedB
#print axioms A.missCase
#print axioms A.rejectPolicy
#print axioms A.rejectHit
#print axioms B.dispatch
#print axioms B.teardown
#print axioms B.exampleNull
#print axioms B.rejectMatches
#print axioms B.rejectReplay
#print axioms rejectMap
#print axioms lostAbsence

open Lean Theseus.Tests
set_option maxHeartbeats 6000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let shared := [``sourceB,``ShiftTest.mapB,``Fact.binding]
  let mapped := [``toAB,``Transport.Shift.Checked.link,``Transported.destroy]
  let checked := [``B.reads,``Fact.matches,``Fact.refresh,``Reads.capture,``Plan.coverage]
  checkPass env [``mappedB] (``LinkedShift.destroy :: checked) (shared ++ mapped)
  checkPass env [``B.dispatch] (``OwnerReset.Replay.parent :: mapped) (shared ++ checked)
  checkPass env [``B.exampleNull] ([``OwnerReset.Replay.parent,``OwnerReset.Replay.both] ++ mapped)
    (shared ++ checked ++ [``B.teardown,``Plan.Checked.reconstruct,``OwnerReset.Replay.support,
      ``OwnerReset.Nested.enter,``OwnerReset.Nested.body,``OwnerReset.Nested.teardown])
  checkPass env [``rejectMap] [``B.rejectReplay,``Fact.matches] (shared ++ [``Pair.Rejection.leaky])
  checkPass env [``B.rejectReplay] [``rejectMap,``OwnerReset.Replay.deletedBody]
    (shared ++ [``Pair.Rejection.leaky,``Fact.matches,``Fact.refresh])
  checkPass env [``A.missCase] [``Count.Replay.parent,``sourceB]
    [``A.reads,``Fact.matches,``Plan.Checked.reconstruct,``Count.Readable.compare]
  checkPass env [``mappedA] [``sourceB,``LinkedShift.advance]
    [``sourceA,``toBA,``Fact.binding,``Transported.advance]
end Shared
