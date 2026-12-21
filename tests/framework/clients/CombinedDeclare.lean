import CombinedFacts
import CombinedIssue

/-! Lift the execution of the two declarations to an indexed rule
with a fresh inventory under an arbitrary caller frame. -/
noncomputable section
namespace Combined.Install
open Theseus Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem declare {p : Program} {f id : String} (sel : Select p f id) :
    Declare p Owner.Provider.names OwnerReset.adopt.key (Owner.Move.view f) := by
  intro γ m k vs zero rt _ room
  have nz : m.blocks.size ≠ 0 := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp zero).choose
  refine Rule.lift (exit := .fall) (out := done m f) (run sel nz rt room) ?_
  dsimp only [declared]
  have grant := issue (γ := γ) (m := m) (out := done m f) (f := f) rt
    (fun _ h => prior h) (sourceReady nz rt) (receiverReady rt) (payload rt)
  iintro ⟨W,-⟩
  ihave W := heap.transport (m := m.enter) (out := m) (fun _ _ h => h) rt $$ W
  imod grant $$ W with ⟨W,A,B⟩
  imodintro
  iframe W A B
  ipureintro
  exact ⟨rfl,rfl,started nz rt⟩

theorem declareAB : Declare Pair.clientAB Native.ab.b Native.ab.ctor viewB :=
  declare selectedAB

theorem declareBA : Declare Pair.clientBA Native.ba.b Native.ba.ctor Owner.Provider.concrete :=
  declare selectedBA

#print axioms selectedAB
#print axioms selectedBA
#print axioms run
#print axioms started
#print axioms declareAB
#print axioms declareBA
end Combined.Install
