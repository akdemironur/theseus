import HistLayout
import HistDrop
import ReuseReset

/-! Moving a method requires new positional evidence. Removing its
deletion changes the effect, even after rebinding at the new index. -/
namespace OwnerReset.Replay.History
open Theseus Theseus.Framework Theseus.Framework.Binding
open Theseus.Framework.Revalidate OwnerDestroy

def first := cpp_select% (select Pair.histLayout_declarations (.destructor "OwnerCell")
  (some "void () noexcept"))
def second := cpp_select% (select Pair.histDrop_declarations (.destructor "OwnerCell")
  (some "void () noexcept"))
def caller := cpp_select% (select Pair.histLayout_declarations (.method "OwnerCell" "reset")
  (some "void (int *) noexcept"))
def later := cpp_select% (select Pair.histDrop_declarations (.method "OwnerCell" "reset")
  (some "void (int *) noexcept"))

def deleteSite (f : Func) : Option String := do
  let .expr (.deleteObj i false _) ← (Occurrence.Node.stmt f.body).atPath [0,0,0] | none
  pure i.atLoc

theorem relocation (a : Args) :
    Pair.b.funcs[1]? = some dropB.fn ∧ Pair.histLayout.funcs[2]? = some first.fn ∧
    first.key = dropB.call.key ∧ caller.fn = reset.fn ∧
    deleteSite first.fn = some "examples/deterministic/b/owner.hpp:13:27" ∧
    ¬Plan.Matches (world a Pair.histLayout) (prior a) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun h => ?_⟩
  have bad : some "examples/deterministic/b/owner.hpp:13:27" =
      some "examples/deterministic/b/owner.hpp:11:27" :=
    congrArg (fun f => f.bind deleteSite) (destructor h).first
  contradiction

def candidate (a : Args) : Plan.Receipt Args plan :=
  let w := world a Pair.histLayout
  ⟨a,w.substitution,plan.capture w,plan.resolve w⟩

theorem changed (a : Args) :
    caller.fn = later.fn ∧ first.key = second.key ∧ first.signature = second.signature ∧
    Pair.histDrop.funcs[2]? = some second.fn ∧ second.fn.body = .seq [.block []] ∧
    (plan.capture (world a Pair.histLayout)).2 = (plan.capture (world a Pair.histDrop)).2 ∧
    Plan.Matches (world a Pair.histLayout) (candidate a) ∧
    ¬Plan.Matches (world a Pair.histDrop) (candidate a) ∧
    ¬Plan.Matches (world a Pair.histDrop) (prior a) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨fixed _ _,rfl,rfl,rfl⟩,fun h => ?_,fun h => ?_⟩
  · have bad : none = some "examples/deterministic/b/owner.hpp:13:27" :=
      congrArg (fun x : plan.Inputs => x.1.functions.head?.bind deleteSite) h.reads
    contradiction
  · have bad : none = some "examples/deterministic/b/owner.hpp:11:27" :=
      congrArg (fun f => f.bind deleteSite) (destructor h).first
    contradiction

#print axioms relocation
#print axioms changed
end OwnerReset.Replay.History
