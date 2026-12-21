import RenewProgram
import RenewClient
import Theseus.Framework.SelectionMode
import Theseus.Framework.LifetimeComposition

/-! Bind both public implementations to the same statement and caller. -/
noncomputable section
namespace Theseus.Tests.Renew
open Logic Logic.Indexed Framework Framework.LifetimeComposition Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 4096

def root := cpp_select% (definition program "main")
def position := cpp_select% (root.position 3)
def site := cpp_select% (position.placement)

theorem selected : At program "main" 3 (.eval site.expression) ∧
    site.name = "d2" ∧ site.info.atLoc = "tests/framework/renew.cpp:7:3" ∧
    atCall.localOwner? site.name = some "d0" ∧ atCall.intSlot? site.name = none ∧
    atCall.lookup site.name = .ok (.loc x) :=
  ⟨⟨root.fn,position.statements,root.found,position.body,position.found⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem entered : Begin site := by
  unfold Begin
  refine To.step rfl rfl ?_
  refine To.step rfl rfl ?_
  refine (Arguments.declLit (out := IntClients.first "d0" 41) rfl rfl).trans ?_
  refine To.step rfl rfl ?_
  let two : Memory := {atCall with scopes := [{names := [("d1",y),("d0",x)],owned := [2,1]},{}]}
  refine (Arguments.declLit (out := two) rfl rfl).trans ?_
  exact To.step rfl rfl (To.step rfl rfl (To.step rfl rfl (To.step rfl rfl (Segment.one rfl rfl))))

theorem slot : Memory.IntSlot atCall "d0" x value := Memory.intSlot_iff.mp rfl

theorem direct : Contract site := by
  intro γ
  apply Renewal.renew (F := iprop(emp)) slot selected.2.2.2.2.2 rfl (.inl rfl)
  · intro m _
    exact .number Eval.lit
  · exact ⟨.num 41,Take.self _⟩
  · exact sep_emp.mp

theorem scalarUpdate (γ : GName) :
    world γ atCall ∗ point γ x 0 41 ⊢ |==> (world γ after ∗ point γ x 1 41) := by
  have pub : HasInt after x successor 41 :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have keep : Preserves atCall after x := by
    intro j b n ne h
    have lt : j < 3 := h.bound
    have diff : 1 ≠ j := ne
    rcases (show j = 0 ∨ j = 2 by omega) with rfl|rfl <;> exact h.transport rfl rfl
  have update := change_point (γ := γ) (g := 0) (n := 41) pub keep
  rw [show successor.generation = 1 from rfl] at update
  exact update

/-- A separate route through the lifetime fragment. The scalar action
    proves the outside frame and path. The indexed update still needs
    both the reservation and issuance of a new generation. -/
theorem fragment (γ : GName) (k : Code) (vs : Stack) :
    Fragment γ program (outside atCall x)
      ⟨.eval site.expression :: k,vs,.fall,atCall⟩ ⟨k,vs,.value (.ptr x),after⟩
      (point γ x 0 41) (point γ x 1 41) [] ∧
    Renewal.Published atCall after "d0" x 0 (.num 41) := by
  exact LifetimeComposition.renewal (mid := gap) (site := site) slot selected.2.2.2.2.2 rfl
    (.number Eval.lit) rfl (scalarUpdate γ)

theorem composed : Contract site := by
  intro γ k vs
  obtain ⟨path,pub⟩ := fragment γ k vs
  obtain ⟨mid,out,first,last,update,_⟩ := Indexed.replace
    (γ := γ) (v := .num 41) (w := .num 41) slot rfl trivial
  rw [show atCall.changeScalar "d0" .reuse = .ok (gap,x) from rfl] at first
  cases first
  rw [show gap.initScalar x (.num 41) = .ok after from rfl] at last
  cases last
  have change : heap γ atCall ∗ integer γ x 0 41 ⊢ |==> (heap γ after ∗ integer γ x 1 41) := update
  apply path.indexed
  dsimp only
  iintro start
  imod change $$ start with ⟨W,C⟩
  imodintro
  iframe W C
  ipureintro
  exact ⟨rfl,rfl,pub⟩

theorem directResult : Result program := client entered direct (fun _ => rfl)
theorem composedResult : Result program := client entered composed (fun _ => rfl)

theorem verified : VerifiedMain program (· = 48) (fun _ => False) := composedResult.verified

#print axioms selected
#print axioms entered
#print axioms direct
#print axioms fragment
#print axioms composed
#print axioms directResult
#print axioms composedResult
#print axioms verified
end Theseus.Tests.Renew
