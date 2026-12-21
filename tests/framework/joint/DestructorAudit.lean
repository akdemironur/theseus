import Destructor
import tests.framework.AuditModules
import Theseus.Library.IntList.Links
import Theseus.Applications.ChainLifetime
import Theseus.Library.IntList.Implementation

/-! Countermodel to global dispatch and an exact installed invocation.
    The synthetic caller state is an admissible local cut. No reachability
    claim from main is needed for this control. -/
noncomputable section
namespace Theseus.Tests.JointDestructor.Audit
open Framework Logic Logic.Indexed Library Library.IntList IntList.Destructor
open Applications.Nodes Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def list : Site := ⟨"d11",1⟩
def head : Node := ⟨3,17⟩
def whole : Addr := ⟨6,0⟩
def sub : Addr := ⟨7,0⟩

def before : Memory :=
  { blocks := #[none,some (list.header .live),some (list.member (.ptr head.loc)),
      some head.header,some (head.payload (.num 17)),some (head.link (.ptr .null)),
      some {storage := .auto, size := 1, fill := .uninit, cells := ∅, ty := some (.record "D"),
            fields := [⟨"base:B",false,some sub,0⟩], recordBytes := 1, phase := .destroying},
      some {storage := .member, size := 1, fill := .uninit, cells := ∅, ty := some (.record "B"),
            derivedRoot := some whole, position := some (6,0), recordBytes := 1, phase := .destroying}] }

def pending := [Instr.destroyMembers (.loc sub)]
def inner := Method.body cls list.loc .none (during before list)
def rest := reclaimTail (single list) dtorName pending

theorem ready : Ready before list [head] := by
  refine ⟨by decide,rfl,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    .cons ⟨by decide,rfl,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
      ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩⟩ .nil,by simp [separated],?_⟩
  intro j own
  simp only [inside_cons,inside_nil,or_false]
  simp only [list,head,Site.owns,Node.owns] at *
  omega

/-- The inner clear dispatches on the live location of the destroying
    list. A different pending cleanup dispatches to a base subobject. -/
theorem localOnly :
    dispatchPhase inner (.loc list.loc) rest = .loc list.loc ∧
    dispatchPhase inner (.loc whole) rest = .loc sub ∧ ¬Object.Ordinary rest := by
  refine ⟨rfl,rfl,?_⟩
  intro ordinary
  have eq : Value.loc sub = .loc whole := ordinary inner (.loc whole)
  cases eq

/-- Keeping only the storage permission misses the parameter's live
    pointer element at the same block. -/
theorem missingCell :
    ¬ Covers inner [(ownerKey 8,.owner .auto (.ptr ty) 1)] (· = 8) := by
  intro covers
  have env := (Environment.frame (arg := .none) (Destructor.ready ready) trivial).enter
  have valid : Valid inner (cellKey ⟨8,0⟩) (.cell 0 (.ptr ty) .live (.ptr list.loc)) :=
    .element env.self
  have impossible := covers _ _ valid rfl
  exact (by decide : cellKey ⟨8,0⟩ ∉ [ownerKey 8]) impossible

theorem run (γ : GName) :
    Segment program (.live (.destroy dtorName (.loc list.loc) :: pending) [] before)
      (.live pending [] (out before list [head])) [.entered ⟨list.loc,0,dtorName⟩] ∧
    Destroyed list [head] before (out before list [head]) ∧
    (out before list [head]).blocks.size = 11 ∧
    (out before list [head]).blocks[sub.block]? = before.blocks[sub.block]? ∧
    (out before list [head]).blocks[head.data.block]? = some none ∧
    (heap γ before ∗ representation γ list [head] ⊢ |==> heap γ (out before list [head])) := by
  obtain ⟨path,done,_,update⟩ := finish (γ := γ) (k := pending) (vs := []) linked ready rfl (by decide)
  refine ⟨path,done,done.size,done.other _ (by decide) ?_,
    done.expired _ (.inr ⟨head,.head _,by simp [Node.owns,Node.data]⟩),update⟩
  simp [footprint,Site.owns,Node.owns,list,head,sub]

open Lean

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let current := (← getConstInfo ``JointDestructor.destroy).type
  for old in [``Applications.Nodes.destroy,``IntList.destroy_spec] do
    unless Kernel.isDefEqGuarded env {} current (← getConstInfo old).type do
      throwError "changed destructor contract compared with {old}"
  let blocked := [``Applications.Nodes.destroy,``endPath,``clearPath,``IntList.destroy,
    ``IntList.destroy_spec,``IntList.clear,``IntList.clear_loop,``IntList.implementation,
    ``JointDrain.clear,``JointDrain.traversal,``representation.retire,`Theseus.run]
  let steps := [``walk,``JointLoop.Model.Laws.continueFrom,``JointLoop.Model.Laws.advance,
    ``JointLoop.Model.Laws.stop,``JointLoop.Model.Prefix.advance,``JointLoop.Model.Laws.cleanup,
    ``JointDrain.exchange,``JointDrain.laws,``IntList.clear_step,``JointDrain.position]
  let call := [``finish,``nested,``beginPhase,``acquire,``release,``retireEmpty,``parameter,
    ``Definition.finalCall,``OneField.teardown,``destructorPhase,``framedDrain,``heap.exchange]
  checkPass env [``JointDestructor.destroy] blocked (call ++ steps)
  checkPass env [``nested] (blocked ++ [``finish,``JointDestructor.destroy]) steps
  checkPass env [``run] blocked (call ++ steps ++ [``linked,``ready,``program])
  checkModules env [`Destructor] blocked (``JointDestructor.destroy :: call ++ steps)

#print axioms ready
#print axioms localOnly
#print axioms missingCell
#print axioms run

end Theseus.Tests.JointDestructor.Audit
