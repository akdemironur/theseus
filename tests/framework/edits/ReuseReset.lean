import Replace
import Compare
import Shift
import Theseus.Framework.Revalidate

/-! Retain the null case of reset inside its two-branch parent. The
    non-null sibling allocates an extra local in the current import.
    The complete destructor lookup also feeds the AB transport proof. -/
noncomputable section
namespace OwnerReset.Replay
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library OwnerDestroy
open Theseus.Framework.Revalidate
open Iris Iris.BI
local bi (IProp CppGF)

def ctor := cpp_select% (select Pair.editB_declarations (.constructor "OwnerCell")
  (some "void (int *) noexcept"))
def edited : Source.Selected Pair.editB (Source.remaining Pair.Edits.newReset.fn) :=
  ⟨Pair.editB_declarations,Pair.Edits.newReset,ctor,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Args where
  m : Memory
  s : Unique.Site
  x : Unique.Holding

def inputs (a : Args) : Prop := Supports a.m a.s (Unique.targetOf a.x)

def cleanup : Task :=
  ⟨``Nested.enter,[0,1],[(0,.write),(1,.consume)],[dropB.call.key],[.value],7⟩
def rule : Candidate := ⟨``Nested.enter,cleanup,20,1⟩
def cfg : Revalidate.Policy :=
  ⟨[⟨``Replace.dropSaved,{cleanup with lifetime := [], slots := 3},10,1⟩,rule],[],2⟩

def plan : Plan :=
  .both (.call dropB.call.key)
    (.both (.layout dropB.owner) (.both (.call adopt.key)
      (.both (.site reset.key 4 [0,0,0]) (.both (.site reset.key 4 [0,0,1]) (.search cleanup)))))

def world (a : Args) (p : Program) : World Args :=
  ⟨p,cfg,a,[some ("this",.ptr (.record dropB.owner)),some ("d3",.ptr .int),
    some (binding.id,binding.ty)]⟩

theorem fixed (a : Args) (p : Program) : (world a p).Settled := by
  simp [World.Settled,world]

def prior (a : Args) : Plan.Receipt Args plan :=
  ⟨a,(world a Pair.b).substitution,plan.capture (world a Pair.b),
    (dropB.call,[dropB.record],Binding.read Pair.b adopt.key,focus Pair.b reset.key 4 [0,0,0],
      focus Pair.b reset.key 4 [0,0,1],some rule)⟩

def word (m : Memory) : Word := [.entered ⟨⟨m.blocks.size+2,0⟩,0,dropB.call.key⟩]

def Transfer (a : Args) (p : Program) (y : Unique.Holding) (cost : Nat) (events : Word) : Prop :=
  ∀ (γ : GName) (i : Info) (order : List Nat) (stack vs : Stack) (k : Code),
    gather order stack = ([.ptr a.s.loc,Unique.ptr (Unique.targetOf y)],vs) →
    Object.Ordinary k → a.m.blocks.size + cost ≤ 2^31 →
    Indexed.Rule γ p (.live (.invoke i reset.key order :: k) stack a.m)
      a.m iprop(tickets γ (resources a.s a.x) ∗ Unique.asset γ y) k vs
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = events ∧
        Ready out a.s (Unique.targetOf y) ∧
        Unique.Post a.m out cost (· = a.s.member) (Unique.targetOf a.x)⌝ ∗
        tickets γ (resources a.s y)))

/-- The sibling can change freely. The selection evidence identifies
    the unmodified guard, constructor, null arm and its continuation. -/
structure Retained (a : Args) (ans : plan.Answer) : Prop where
  selected : ans.2.2.2.2.2 = some rule
  lookup : ans.1 = dropB.call
  apply : ∀ {p : Program} {ss : List Stmt}, Source.Selected p ss →
    p.records[0]? = some dropB.record → p.funcs[1]? = some dropB.fn →
    Binding.Holds p ans.1 → Transfer a p none 7 (word a.m)

def law : Plan.Law Args plan := ⟨inputs,Retained⟩

def Parent (a : Args) (p : Program) (pay : Nat) : Prop :=
  Transfer a p none 7 (word a.m) ∧
  ∀ j n, Unique.Target a.m (some j) → a.m.blocks[0]? = some none →
    Transfer a p (some (j,n)) pay []

/-- Project the same actual read as the source requirement of the
    declaration shift. Preserve the first match and noexcept competitors. -/
theorem destructor {a : Args} {p : Program} (h : Plan.Matches (world a p) (prior a)) :
    Binding.Holds p dropB.call := by
  have same : Binding.read p dropB.call.key = Binding.read Pair.b dropB.call.key :=
    congrArg Prod.fst h.reads
  have fromSource : Binding.Holds Pair.b dropB.call := ShiftTest.mapB.source
  rw [fromSource.exactRead] at same
  exact ⟨congrArg Binding.Read.functions same,congrArg Binding.Read.constant same⟩

theorem parent (a : Args) (support : inputs a) :
    Parent a Pair.b 2 ∧ Parent a Pair.editB 3 ∧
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
  have before : Retained a (prior a).answer := old.proof support
  obtain ⟨agrees,_,restored⟩ := old.use current support
  have after : Retained a (prior a).answer := restored
  refine ⟨⟨before.apply Source.selected rfl rfl validB.binding,?_⟩,
    ⟨after.apply edited rfl rfl (destructor current),?_⟩,agrees⟩
  · intro j n target null γ i order stack vs k args ordinary room
    apply Replace.liftReplacement (y := some (j,n)) support target
    intro h
    refine (Replace.enter Source.selected h target null args ordinary room).trans ?_
    rw [Replace.old Source.selected (Source.info "30:5" .void) "30:12" "31:5" "31:11" rfl]
    refine (Replace.dropOld h "30:12" _ _ _).trans ?_
    exact (Replace.assign (u := .none) h trivial trivial "31:5" "31:11" _ _).trans Replace.oldExit
  · intro j n target null γ i order stack vs k args ordinary room
    apply Replace.liftReplacement (y := some (j,n)) support target
    intro h
    refine (Replace.enter edited h target null args ordinary (by omega)).trans ?_
    rw [Replace.revised edited (Source.info "31:5" .void) "30:20" "31:12" "32:5" "32:11" rfl]
    refine (Replace.capture h "30:20" room _ _).trans ?_
    refine (Replace.dropSaved h "31:12" _ _ _).trans ?_
    exact (Replace.assign (u := Replace.localPtr (Unique.targetOf a.x)) h
      (by change "d5" ≠ "this"; decide) (by change "d5" ≠ "d3"; decide)
      "32:5" "32:11" _ _).trans Replace.newExit

#print axioms parent
#print axioms destructor
#print axioms edited

end OwnerReset.Replay
