import ReuseCount
import ReuseReset
import Rejection
import Binding
import Transported
import tests.framework.KernelDeps

/-! The two revalidated parents on inhabited arguments. Audit the
    transitive declaration dependencies of both proof terms. -/
noncomputable section
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Theseus.Framework Theseus.Framework.Revalidate
open Iris Iris.BI
local bi (IProp CppGF)

namespace Count.Replay
open Witness

def exampleArgs (x y : Int) : Args := ⟨site,start x y,0,0,x,y,iterator,zero⟩

theorem run (x y : Int) :
    Iteration (exampleArgs x y) Pair.editA edited :=
  (parent (exampleArgs x y) ⟨cursor x y,input x y,counter x y,initial,Nat.zero_lt_one⟩).2.1

theorem located (a : Args) (now : Plan.Matches (world a Pair.editA) (prior a)) :
    ∃ atTest : Occurrence.At Pair.editA ⟨``Pair.editA,[1,1,0,0]⟩ selected.key selected.signature
        9 (.expr compareExpr),
      Pair.editA.funcs.filter (·.name == selected.key) = [atTest.decl.fn] := by
  have read : focus Pair.editA selected.key 9 [1,1,0,0] =
      some ⟨selected.key,selected.fn.params,selected.signature,.expr compareExpr⟩ :=
    congrArg (fun result : plan.Inputs => result.1.1) now.reads
  obtain ⟨atTest,_,_,unique⟩ := focus_at ``Pair.editA read
  exact ⟨atTest,unique⟩

/-- Insert a new preferred comparison at the front. The earlier
    comparison remains registered, and the syntax has not moved. -/
theorem newWinner (a : Args) :
    let best := {comparison with priority := 100, cost := 1}
    let cfg := {policy with rules := best :: policy.rules, fuel := 4}
    let new := {world a Pair.editA with policy := cfg}
    cfg.choose test = some best ∧ comparison ∈ cfg.rules ∧
      ¬Plan.Matches new (prior a) := by
  intro best cfg new
  refine ⟨rfl,by simp [cfg,policy],fun check => ?_⟩
  have bad : 4 = 3 := congrArg (fun x : plan.Inputs => x.2.2.1.rules.length) check.reads
  contradiction

#print axioms run
#print axioms located
#print axioms newWinner
end Count.Replay

namespace OwnerReset.Replay
open BindingTest (allocation exampleSite)

def old : Unique.Holding := some (1,23)
def incoming : Unique.Holding := some (4,17)
def store : Memory :=
  {blocks := #[none,some allocation,some ((OwnerDestroy.cell exampleSite).header .live),
    some (exampleSite.image (some 1)),some TransportWitness.payload]}
def actual : Args := ⟨store,exampleSite,old⟩
def batch := OwnerDestroy.resources exampleSite old ++ Unique.payload incoming

theorem support : inputs actual := by
  have h : OwnerDestroy.Ready store exampleSite (some 1) :=
    ⟨by decide,by decide,rfl,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
      allocation,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  exact h.supports

theorem issued (γ : GName) :
    heap γ {} ⊢ |==> (heap γ store ∗ tickets γ (OwnerDestroy.resources exampleSite old) ∗
      Unique.asset γ incoming) := by
  have issue : heap γ {} ⊢ |==> (heap γ store ∗ tickets γ batch) :=
    issue_checked (by decide) rfl
  unfold batch at issue
  iintro W
  imod issue $$ W with ⟨W,T⟩
  ihave ⟨R,P⟩ := (tickets.append _ _).1 $$ T
  imodintro
  iframe W R
  iapply Unique.payload.asset.1 $$ P

theorem both :
    Transfer actual Pair.editB none 7 (word store) ∧
    Transfer actual Pair.b incoming 2 [] ∧ Transfer actual Pair.editB incoming 3 [] ∧
    ¬Unique.Apart old old := by
  have target : Unique.Target store (some 4) :=
    ⟨TransportWitness.payload,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨before,after,_⟩ := parent actual support
  exact ⟨after.1,before.2 4 17 target rfl,after.2 4 17 target rfl,fun h => h 1 rfl rfl⟩

/-- One dependency mutation challenges both consumers of the same
    nominal destructor. The compatible reset edit remains accepted. -/
theorem deletedBody (a : Args) :
    Plan.Matches (world a Pair.editB) (prior a) ∧
    ¬Plan.Matches (world a Pair.Rejection.leaky) (prior a) ∧
    ¬Transport.Realization ShiftTest.b.action Pair.Rejection.leaky Pair.ab ShiftTest.destroy := by
  have bad : ¬Binding.Holds Pair.Rejection.leaky OwnerDestroy.dropB.call := by
    intro present
    have eq := congrArg (fun fn => fn.map Func.body) present.first
    change some Stmt.skip = some OwnerDestroy.dropB.fn.body at eq
    cases eq
  exact ⟨⟨fixed _ _,rfl,rfl,rfl⟩,fun now => bad (destructor now),fun move => bad move.source⟩

#print axioms issued
#print axioms both
#print axioms deletedBody
end OwnerReset.Replay

namespace ReplayAudit
open Lean Theseus.Tests
set_option maxHeartbeats 5000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let core := [``Plan.Checked.use,``Plan.Checked.revalidate,``Plan.coverage,``Plan.resolve,
    ``Plan.capture,``Revalidate.Policy.choose]
  checkPass env [``Count.Replay.parent] [``OwnerReset.Replay.parent,``Pair.editB]
    (core ++ [``Count.Cursor.advance,``Count.Counter.assign,``Count.Counter.increment,
      ``Count.Readable.compare,``Pair.a,``Pair.editA])
  checkPass env [``OwnerReset.Replay.parent] [``Count.Replay.parent,``Pair.editA]
    (core ++ [``OwnerReset.Nested.enter,``OwnerReset.Nested.body,``OwnerReset.Replace.capture,
      ``OwnerReset.Replace.dropSaved,``OwnerReset.Replace.dropOld,``OwnerReset.Replace.liftReplacement,
      ``ShiftTest.mapB,``Pair.b,``Pair.editB])
  checkPass env [``Plan.Matches,``Plan.capture] [``Plan.resolve,``Revalidate.Policy.choose]
    [``Binding.read,``focus]
end ReplayAudit
