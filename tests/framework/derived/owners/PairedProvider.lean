import PairedPublic
import PairedFacts
import PairedIssue

/-! From the selected pointer constructor to the indexed two-local rule.
    No allocation address, source label or caller-local spelling is fixed. -/
noncomputable section
namespace DerivedPair.Shape
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem provision {p : Program} {f : String} {q : Input} (r : Shape)
    (distinct : r.left ≠ r.right) (fit : Fits r.payload) (sel : Select p f q) :
    r.Provision p Owner.Provider.names q.key (Owner.Move.view f) := by
  intro γ m k vs zero rt _ room
  have nz : m.blocks.size ≠ 0 := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp zero).choose
  refine Rule.lift (exit := .fall) (out := r.done m f) (r.run fit sel nz rt room) ?_
  have grant := r.issue (γ := γ) (m := m) (out := r.done m f) (f := f)
    (fun _ h => prior h) (sourceReady nz rt) (receiverReady rt) (payloadSlot rt)
  iintro ⟨W,-⟩
  ihave W := heap.transport (m := m.enter) (out := m) (fun _ _ h => h) rt $$ W
  imod grant $$ W with ⟨W,A,B⟩
  imodintro
  iframe W A B
  ipureintro
  exact ⟨rfl,rfl,started distinct nz rt⟩

/-- Read the formal and preserve both annotations. A successful parse alone
    cannot justify the call. Constructor.select checks the complete body. -/
def inputOf {p : Program} (ctor : Definition p) : Except (List String) Input := do
  let [_,arg] := ctor.fn.params | throw ["expected one explicit argument"]
  let .seq [.fieldInit _ (.cast i "LValueToRValue" (.var j id)),.block []] := ctor.fn.body
    | throw ["expected a direct field initializer"]
  unless id == arg.id do throw ["initializer reads a different argument"]
  return ⟨ctor.key,arg.id,i,j⟩

end DerivedPair.Shape
